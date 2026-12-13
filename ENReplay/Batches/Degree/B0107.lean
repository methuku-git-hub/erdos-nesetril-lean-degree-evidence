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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import ENReplay.Keys.P010

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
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
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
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
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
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
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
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
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-332413) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02470, maskMove0), (EN.Certificate.SharedKeys.v06186, maskMove1), (EN.Certificate.SharedKeys.v07353, maskMove2), (EN.Certificate.SharedKeys.v09650, maskMove3), (EN.Certificate.SharedKeys.v10096, maskMove4), (EN.Certificate.SharedKeys.v12357, maskMove5), (EN.Certificate.SharedKeys.v12463, maskMove6), (EN.Certificate.SharedKeys.v12859, maskMove7), (EN.Certificate.SharedKeys.v13174, maskMove8), (EN.Certificate.SharedKeys.v09701, maskMove9), (EN.Certificate.SharedKeys.v10173, maskMove10), (EN.Certificate.SharedKeys.v12925, maskMove11), (EN.Certificate.SharedKeys.v13284, maskMove12), (EN.Certificate.SharedKeys.v12942, maskMove13), (EN.Certificate.SharedKeys.v13301, maskMove14), (EN.Certificate.SharedKeys.v14523, maskMove15), (EN.Certificate.SharedKeys.v14584, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-332413) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-321521) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02469, maskMove17), (EN.Certificate.SharedKeys.v06127, maskMove18), (EN.Certificate.SharedKeys.v07369, maskMove19), (EN.Certificate.SharedKeys.v12393, maskMove20), (EN.Certificate.SharedKeys.v12490, maskMove21), (EN.Certificate.SharedKeys.v09701, maskMove9), (EN.Certificate.SharedKeys.v10173, maskMove10), (EN.Certificate.SharedKeys.v12925, maskMove11), (EN.Certificate.SharedKeys.v13284, maskMove12), (EN.Certificate.SharedKeys.v09701, maskMove22), (EN.Certificate.SharedKeys.v10173, maskMove23), (EN.Certificate.SharedKeys.v12925, maskMove24), (EN.Certificate.SharedKeys.v13284, maskMove25), (EN.Certificate.SharedKeys.v12942, maskMove13), (EN.Certificate.SharedKeys.v13301, maskMove14), (EN.Certificate.SharedKeys.v14523, maskMove15), (EN.Certificate.SharedKeys.v14584, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1771651) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06080, maskMove26), (EN.Certificate.SharedKeys.v16528, maskMove27), (EN.Certificate.SharedKeys.v17297, maskMove28), (EN.Certificate.SharedKeys.v18635, maskMove29), (EN.Certificate.SharedKeys.v19552, maskMove30), (EN.Certificate.SharedKeys.v18635, maskMove31), (EN.Certificate.SharedKeys.v19552, maskMove32), (EN.Certificate.SharedKeys.v22918, maskMove33), (EN.Certificate.SharedKeys.v23282, maskMove34), (EN.Certificate.SharedKeys.v22109, maskMove35), (EN.Certificate.SharedKeys.v24294, maskMove36), (EN.Certificate.SharedKeys.v25867, maskMove37), (EN.Certificate.SharedKeys.v26775, maskMove38), (EN.Certificate.SharedKeys.v25867, maskMove39), (EN.Certificate.SharedKeys.v26775, maskMove40), (EN.Certificate.SharedKeys.v30458, maskMove41), (EN.Certificate.SharedKeys.v30941, maskMove42), (EN.Certificate.SharedKeys.v25140, maskMove43), (EN.Certificate.SharedKeys.v25198, maskMove44), (EN.Certificate.SharedKeys.v28284, maskMove45), (EN.Certificate.SharedKeys.v28374, maskMove46), (EN.Certificate.SharedKeys.v28284, maskMove47), (EN.Certificate.SharedKeys.v28374, maskMove48), (EN.Certificate.SharedKeys.v31352, maskMove49), (EN.Certificate.SharedKeys.v31701, maskMove50), (EN.Certificate.SharedKeys.v32092, maskMove51), (EN.Certificate.SharedKeys.v32560, maskMove52), (EN.Certificate.SharedKeys.v32681, maskMove53), (EN.Certificate.SharedKeys.v32825, maskMove54), (EN.Certificate.SharedKeys.v32681, maskMove55), (EN.Certificate.SharedKeys.v32825, maskMove56), (EN.Certificate.SharedKeys.v32937, maskMove57), (EN.Certificate.SharedKeys.v33064, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (371) 524288, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06079, maskMove26), (EN.Certificate.SharedKeys.v16748, maskMove59), (EN.Certificate.SharedKeys.v17297, maskMove28), (EN.Certificate.SharedKeys.v19405, maskMove60), (EN.Certificate.SharedKeys.v19552, maskMove30), (EN.Certificate.SharedKeys.v19405, maskMove61), (EN.Certificate.SharedKeys.v19552, maskMove32), (EN.Certificate.SharedKeys.v23218, maskMove62), (EN.Certificate.SharedKeys.v23282, maskMove34), (EN.Certificate.SharedKeys.v24176, maskMove63), (EN.Certificate.SharedKeys.v24294, maskMove36), (EN.Certificate.SharedKeys.v26543, maskMove64), (EN.Certificate.SharedKeys.v26775, maskMove38), (EN.Certificate.SharedKeys.v26543, maskMove65), (EN.Certificate.SharedKeys.v26775, maskMove40), (EN.Certificate.SharedKeys.v30892, maskMove66), (EN.Certificate.SharedKeys.v30941, maskMove42), (EN.Certificate.SharedKeys.v24567, maskMove67), (EN.Certificate.SharedKeys.v25198, maskMove44), (EN.Certificate.SharedKeys.v27561, maskMove68), (EN.Certificate.SharedKeys.v28374, maskMove46), (EN.Certificate.SharedKeys.v27561, maskMove69), (EN.Certificate.SharedKeys.v28374, maskMove48), (EN.Certificate.SharedKeys.v31652, maskMove70), (EN.Certificate.SharedKeys.v31701, maskMove50), (EN.Certificate.SharedKeys.v32525, maskMove71), (EN.Certificate.SharedKeys.v32560, maskMove52), (EN.Certificate.SharedKeys.v32747, maskMove72), (EN.Certificate.SharedKeys.v32825, maskMove54), (EN.Certificate.SharedKeys.v32747, maskMove73), (EN.Certificate.SharedKeys.v32825, maskMove56), (EN.Certificate.SharedKeys.v32995, maskMove74), (EN.Certificate.SharedKeys.v33064, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-590687) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06078, maskMove75), (EN.Certificate.SharedKeys.v18387, maskMove76), (EN.Certificate.SharedKeys.v18635, maskMove29), (EN.Certificate.SharedKeys.v19405, maskMove60), (EN.Certificate.SharedKeys.v19552, maskMove30), (EN.Certificate.SharedKeys.v22679, maskMove77), (EN.Certificate.SharedKeys.v22918, maskMove33), (EN.Certificate.SharedKeys.v23218, maskMove62), (EN.Certificate.SharedKeys.v23282, maskMove34), (EN.Certificate.SharedKeys.v25739, maskMove78), (EN.Certificate.SharedKeys.v25867, maskMove37), (EN.Certificate.SharedKeys.v26543, maskMove64), (EN.Certificate.SharedKeys.v26775, maskMove38), (EN.Certificate.SharedKeys.v30418, maskMove79), (EN.Certificate.SharedKeys.v30458, maskMove41), (EN.Certificate.SharedKeys.v30892, maskMove66), (EN.Certificate.SharedKeys.v30941, maskMove42), (EN.Certificate.SharedKeys.v27424, maskMove80), (EN.Certificate.SharedKeys.v28284, maskMove45), (EN.Certificate.SharedKeys.v27561, maskMove68), (EN.Certificate.SharedKeys.v28374, maskMove46), (EN.Certificate.SharedKeys.v31312, maskMove81), (EN.Certificate.SharedKeys.v31352, maskMove49), (EN.Certificate.SharedKeys.v31652, maskMove70), (EN.Certificate.SharedKeys.v31701, maskMove50), (EN.Certificate.SharedKeys.v32615, maskMove82), (EN.Certificate.SharedKeys.v32681, maskMove53), (EN.Certificate.SharedKeys.v32747, maskMove72), (EN.Certificate.SharedKeys.v32825, maskMove54), (EN.Certificate.SharedKeys.v32879, maskMove83), (EN.Certificate.SharedKeys.v32937, maskMove57), (EN.Certificate.SharedKeys.v32995, maskMove74), (EN.Certificate.SharedKeys.v33064, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-590687) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-546343) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06077, maskMove26), (EN.Certificate.SharedKeys.v21767, maskMove84), (EN.Certificate.SharedKeys.v22109, maskMove35), (EN.Certificate.SharedKeys.v24176, maskMove63), (EN.Certificate.SharedKeys.v24294, maskMove36), (EN.Certificate.SharedKeys.v25739, maskMove78), (EN.Certificate.SharedKeys.v25867, maskMove37), (EN.Certificate.SharedKeys.v26543, maskMove64), (EN.Certificate.SharedKeys.v26775, maskMove38), (EN.Certificate.SharedKeys.v25739, maskMove85), (EN.Certificate.SharedKeys.v25867, maskMove39), (EN.Certificate.SharedKeys.v26543, maskMove65), (EN.Certificate.SharedKeys.v26775, maskMove40), (EN.Certificate.SharedKeys.v30418, maskMove79), (EN.Certificate.SharedKeys.v30458, maskMove41), (EN.Certificate.SharedKeys.v30892, maskMove66), (EN.Certificate.SharedKeys.v30941, maskMove42), (EN.Certificate.SharedKeys.v32058, maskMove86), (EN.Certificate.SharedKeys.v32092, maskMove51), (EN.Certificate.SharedKeys.v32525, maskMove71), (EN.Certificate.SharedKeys.v32560, maskMove52), (EN.Certificate.SharedKeys.v32615, maskMove82), (EN.Certificate.SharedKeys.v32681, maskMove53), (EN.Certificate.SharedKeys.v32747, maskMove72), (EN.Certificate.SharedKeys.v32825, maskMove54), (EN.Certificate.SharedKeys.v32615, maskMove87), (EN.Certificate.SharedKeys.v32681, maskMove55), (EN.Certificate.SharedKeys.v32747, maskMove73), (EN.Certificate.SharedKeys.v32825, maskMove56), (EN.Certificate.SharedKeys.v32879, maskMove83), (EN.Certificate.SharedKeys.v32937, maskMove57), (EN.Certificate.SharedKeys.v32995, maskMove74), (EN.Certificate.SharedKeys.v33064, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1936235) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06076, maskMove26), (EN.Certificate.SharedKeys.v24162, maskMove88), (EN.Certificate.SharedKeys.v25140, maskMove43), (EN.Certificate.SharedKeys.v24567, maskMove67), (EN.Certificate.SharedKeys.v25198, maskMove44), (EN.Certificate.SharedKeys.v27424, maskMove80), (EN.Certificate.SharedKeys.v28284, maskMove45), (EN.Certificate.SharedKeys.v27561, maskMove68), (EN.Certificate.SharedKeys.v28374, maskMove46), (EN.Certificate.SharedKeys.v27424, maskMove89), (EN.Certificate.SharedKeys.v28284, maskMove47), (EN.Certificate.SharedKeys.v27561, maskMove69), (EN.Certificate.SharedKeys.v28374, maskMove48), (EN.Certificate.SharedKeys.v31312, maskMove81), (EN.Certificate.SharedKeys.v31352, maskMove49), (EN.Certificate.SharedKeys.v31652, maskMove70), (EN.Certificate.SharedKeys.v31701, maskMove50), (EN.Certificate.SharedKeys.v32058, maskMove86), (EN.Certificate.SharedKeys.v32092, maskMove51), (EN.Certificate.SharedKeys.v32525, maskMove71), (EN.Certificate.SharedKeys.v32560, maskMove52), (EN.Certificate.SharedKeys.v32615, maskMove82), (EN.Certificate.SharedKeys.v32681, maskMove53), (EN.Certificate.SharedKeys.v32747, maskMove72), (EN.Certificate.SharedKeys.v32825, maskMove54), (EN.Certificate.SharedKeys.v32615, maskMove87), (EN.Certificate.SharedKeys.v32681, maskMove55), (EN.Certificate.SharedKeys.v32747, maskMove73), (EN.Certificate.SharedKeys.v32825, maskMove56), (EN.Certificate.SharedKeys.v32879, maskMove83), (EN.Certificate.SharedKeys.v32937, maskMove57), (EN.Certificate.SharedKeys.v32995, maskMove74), (EN.Certificate.SharedKeys.v33064, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2273291) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06086, maskMove26), (EN.Certificate.SharedKeys.v16529, maskMove27), (EN.Certificate.SharedKeys.v17298, maskMove28), (EN.Certificate.SharedKeys.v18636, maskMove29), (EN.Certificate.SharedKeys.v19553, maskMove30), (EN.Certificate.SharedKeys.v18636, maskMove31), (EN.Certificate.SharedKeys.v19553, maskMove32), (EN.Certificate.SharedKeys.v22919, maskMove33), (EN.Certificate.SharedKeys.v23283, maskMove34), (EN.Certificate.SharedKeys.v22118, maskMove35), (EN.Certificate.SharedKeys.v24295, maskMove36), (EN.Certificate.SharedKeys.v25868, maskMove37), (EN.Certificate.SharedKeys.v26776, maskMove38), (EN.Certificate.SharedKeys.v25868, maskMove39), (EN.Certificate.SharedKeys.v26776, maskMove40), (EN.Certificate.SharedKeys.v30459, maskMove41), (EN.Certificate.SharedKeys.v30942, maskMove42), (EN.Certificate.SharedKeys.v25139, maskMove43), (EN.Certificate.SharedKeys.v25197, maskMove44), (EN.Certificate.SharedKeys.v28283, maskMove45), (EN.Certificate.SharedKeys.v28373, maskMove46), (EN.Certificate.SharedKeys.v28283, maskMove47), (EN.Certificate.SharedKeys.v28373, maskMove48), (EN.Certificate.SharedKeys.v31351, maskMove49), (EN.Certificate.SharedKeys.v31700, maskMove50), (EN.Certificate.SharedKeys.v32093, maskMove51), (EN.Certificate.SharedKeys.v32561, maskMove52), (EN.Certificate.SharedKeys.v32682, maskMove53), (EN.Certificate.SharedKeys.v32826, maskMove54), (EN.Certificate.SharedKeys.v32682, maskMove55), (EN.Certificate.SharedKeys.v32826, maskMove56), (EN.Certificate.SharedKeys.v32938, maskMove57), (EN.Certificate.SharedKeys.v33065, maskMove58)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-722665) 33554432, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06085, maskMove26), (EN.Certificate.SharedKeys.v16749, maskMove59), (EN.Certificate.SharedKeys.v17298, maskMove28), (EN.Certificate.SharedKeys.v19406, maskMove60), (EN.Certificate.SharedKeys.v19553, maskMove30), (EN.Certificate.SharedKeys.v19406, maskMove61), (EN.Certificate.SharedKeys.v19553, maskMove32), (EN.Certificate.SharedKeys.v23219, maskMove62), (EN.Certificate.SharedKeys.v23283, maskMove34), (EN.Certificate.SharedKeys.v24177, maskMove63), (EN.Certificate.SharedKeys.v24295, maskMove36), (EN.Certificate.SharedKeys.v26544, maskMove64), (EN.Certificate.SharedKeys.v26776, maskMove38), (EN.Certificate.SharedKeys.v26544, maskMove65), (EN.Certificate.SharedKeys.v26776, maskMove40), (EN.Certificate.SharedKeys.v30893, maskMove66), (EN.Certificate.SharedKeys.v30942, maskMove42), (EN.Certificate.SharedKeys.v24566, maskMove67), (EN.Certificate.SharedKeys.v25197, maskMove44), (EN.Certificate.SharedKeys.v27560, maskMove68), (EN.Certificate.SharedKeys.v28373, maskMove46), (EN.Certificate.SharedKeys.v27560, maskMove69), (EN.Certificate.SharedKeys.v28373, maskMove48), (EN.Certificate.SharedKeys.v31651, maskMove70), (EN.Certificate.SharedKeys.v31700, maskMove50), (EN.Certificate.SharedKeys.v32526, maskMove71), (EN.Certificate.SharedKeys.v32561, maskMove52), (EN.Certificate.SharedKeys.v32748, maskMove72), (EN.Certificate.SharedKeys.v32826, maskMove54), (EN.Certificate.SharedKeys.v32748, maskMove73), (EN.Certificate.SharedKeys.v32826, maskMove56), (EN.Certificate.SharedKeys.v32996, maskMove74), (EN.Certificate.SharedKeys.v33065, maskMove58)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (177901) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06084, maskMove75), (EN.Certificate.SharedKeys.v18388, maskMove76), (EN.Certificate.SharedKeys.v18636, maskMove29), (EN.Certificate.SharedKeys.v19406, maskMove60), (EN.Certificate.SharedKeys.v19553, maskMove30), (EN.Certificate.SharedKeys.v22680, maskMove77), (EN.Certificate.SharedKeys.v22919, maskMove33), (EN.Certificate.SharedKeys.v23219, maskMove62), (EN.Certificate.SharedKeys.v23283, maskMove34), (EN.Certificate.SharedKeys.v25740, maskMove78), (EN.Certificate.SharedKeys.v25868, maskMove37), (EN.Certificate.SharedKeys.v26544, maskMove64), (EN.Certificate.SharedKeys.v26776, maskMove38), (EN.Certificate.SharedKeys.v30419, maskMove79), (EN.Certificate.SharedKeys.v30459, maskMove41), (EN.Certificate.SharedKeys.v30893, maskMove66), (EN.Certificate.SharedKeys.v30942, maskMove42), (EN.Certificate.SharedKeys.v27423, maskMove80), (EN.Certificate.SharedKeys.v28283, maskMove45), (EN.Certificate.SharedKeys.v27560, maskMove68), (EN.Certificate.SharedKeys.v28373, maskMove46), (EN.Certificate.SharedKeys.v31311, maskMove81), (EN.Certificate.SharedKeys.v31351, maskMove49), (EN.Certificate.SharedKeys.v31651, maskMove70), (EN.Certificate.SharedKeys.v31700, maskMove50), (EN.Certificate.SharedKeys.v32616, maskMove82), (EN.Certificate.SharedKeys.v32682, maskMove53), (EN.Certificate.SharedKeys.v32748, maskMove72), (EN.Certificate.SharedKeys.v32826, maskMove54), (EN.Certificate.SharedKeys.v32880, maskMove83), (EN.Certificate.SharedKeys.v32938, maskMove57), (EN.Certificate.SharedKeys.v32996, maskMove74), (EN.Certificate.SharedKeys.v33065, maskMove58)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (177901) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-287335) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06083, maskMove26), (EN.Certificate.SharedKeys.v21772, maskMove84), (EN.Certificate.SharedKeys.v22118, maskMove35), (EN.Certificate.SharedKeys.v24177, maskMove63), (EN.Certificate.SharedKeys.v24295, maskMove36), (EN.Certificate.SharedKeys.v25740, maskMove78), (EN.Certificate.SharedKeys.v25868, maskMove37), (EN.Certificate.SharedKeys.v26544, maskMove64), (EN.Certificate.SharedKeys.v26776, maskMove38), (EN.Certificate.SharedKeys.v25740, maskMove85), (EN.Certificate.SharedKeys.v25868, maskMove39), (EN.Certificate.SharedKeys.v26544, maskMove65), (EN.Certificate.SharedKeys.v26776, maskMove40), (EN.Certificate.SharedKeys.v30419, maskMove79), (EN.Certificate.SharedKeys.v30459, maskMove41), (EN.Certificate.SharedKeys.v30893, maskMove66), (EN.Certificate.SharedKeys.v30942, maskMove42), (EN.Certificate.SharedKeys.v32059, maskMove86), (EN.Certificate.SharedKeys.v32093, maskMove51), (EN.Certificate.SharedKeys.v32526, maskMove71), (EN.Certificate.SharedKeys.v32561, maskMove52), (EN.Certificate.SharedKeys.v32616, maskMove82), (EN.Certificate.SharedKeys.v32682, maskMove53), (EN.Certificate.SharedKeys.v32748, maskMove72), (EN.Certificate.SharedKeys.v32826, maskMove54), (EN.Certificate.SharedKeys.v32616, maskMove87), (EN.Certificate.SharedKeys.v32682, maskMove55), (EN.Certificate.SharedKeys.v32748, maskMove73), (EN.Certificate.SharedKeys.v32826, maskMove56), (EN.Certificate.SharedKeys.v32880, maskMove83), (EN.Certificate.SharedKeys.v32938, maskMove57), (EN.Certificate.SharedKeys.v32996, maskMove74), (EN.Certificate.SharedKeys.v33065, maskMove58)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (163929) 33554432, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06082, maskMove26), (EN.Certificate.SharedKeys.v24148, maskMove88), (EN.Certificate.SharedKeys.v25139, maskMove43), (EN.Certificate.SharedKeys.v24566, maskMove67), (EN.Certificate.SharedKeys.v25197, maskMove44), (EN.Certificate.SharedKeys.v27423, maskMove80), (EN.Certificate.SharedKeys.v28283, maskMove45), (EN.Certificate.SharedKeys.v27560, maskMove68), (EN.Certificate.SharedKeys.v28373, maskMove46), (EN.Certificate.SharedKeys.v27423, maskMove89), (EN.Certificate.SharedKeys.v28283, maskMove47), (EN.Certificate.SharedKeys.v27560, maskMove69), (EN.Certificate.SharedKeys.v28373, maskMove48), (EN.Certificate.SharedKeys.v31311, maskMove81), (EN.Certificate.SharedKeys.v31351, maskMove49), (EN.Certificate.SharedKeys.v31651, maskMove70), (EN.Certificate.SharedKeys.v31700, maskMove50), (EN.Certificate.SharedKeys.v32059, maskMove86), (EN.Certificate.SharedKeys.v32093, maskMove51), (EN.Certificate.SharedKeys.v32526, maskMove71), (EN.Certificate.SharedKeys.v32561, maskMove52), (EN.Certificate.SharedKeys.v32616, maskMove82), (EN.Certificate.SharedKeys.v32682, maskMove53), (EN.Certificate.SharedKeys.v32748, maskMove72), (EN.Certificate.SharedKeys.v32826, maskMove54), (EN.Certificate.SharedKeys.v32616, maskMove87), (EN.Certificate.SharedKeys.v32682, maskMove55), (EN.Certificate.SharedKeys.v32748, maskMove73), (EN.Certificate.SharedKeys.v32826, maskMove56), (EN.Certificate.SharedKeys.v32880, maskMove83), (EN.Certificate.SharedKeys.v32938, maskMove57), (EN.Certificate.SharedKeys.v32996, maskMove74), (EN.Certificate.SharedKeys.v33065, maskMove58)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-425113) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02443, maskMove17), (EN.Certificate.SharedKeys.v06093, maskMove1), (EN.Certificate.SharedKeys.v07306, maskMove2), (EN.Certificate.SharedKeys.v09622, maskMove3), (EN.Certificate.SharedKeys.v10061, maskMove4), (EN.Certificate.SharedKeys.v12345, maskMove5), (EN.Certificate.SharedKeys.v12453, maskMove6), (EN.Certificate.SharedKeys.v12839, maskMove7), (EN.Certificate.SharedKeys.v13154, maskMove8), (EN.Certificate.SharedKeys.v09629, maskMove9), (EN.Certificate.SharedKeys.v10075, maskMove10), (EN.Certificate.SharedKeys.v12841, maskMove11), (EN.Certificate.SharedKeys.v13156, maskMove12), (EN.Certificate.SharedKeys.v12890, maskMove13), (EN.Certificate.SharedKeys.v13249, maskMove14), (EN.Certificate.SharedKeys.v14499, maskMove15), (EN.Certificate.SharedKeys.v14560, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06864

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
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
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
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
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
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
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
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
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
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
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
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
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
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-818217) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02447, maskMove0), (EN.Certificate.SharedKeys.v04861, maskMove1), (EN.Certificate.SharedKeys.v07305, maskMove2), (EN.Certificate.SharedKeys.v07306, maskMove3), (EN.Certificate.SharedKeys.v10061, maskMove4), (EN.Certificate.SharedKeys.v07338, maskMove5), (EN.Certificate.SharedKeys.v10072, maskMove6), (EN.Certificate.SharedKeys.v12453, maskMove7), (EN.Certificate.SharedKeys.v13154, maskMove8), (EN.Certificate.SharedKeys.v07340, maskMove9), (EN.Certificate.SharedKeys.v12454, maskMove10), (EN.Certificate.SharedKeys.v10075, maskMove11), (EN.Certificate.SharedKeys.v13156, maskMove12), (EN.Certificate.SharedKeys.v10146, maskMove13), (EN.Certificate.SharedKeys.v13247, maskMove14), (EN.Certificate.SharedKeys.v13249, maskMove15), (EN.Certificate.SharedKeys.v14560, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1045613) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02444, maskMove0), (EN.Certificate.SharedKeys.v06091, maskMove17), (EN.Certificate.SharedKeys.v07305, maskMove2), (EN.Certificate.SharedKeys.v09622, maskMove18), (EN.Certificate.SharedKeys.v10061, maskMove4), (EN.Certificate.SharedKeys.v09626, maskMove19), (EN.Certificate.SharedKeys.v10072, maskMove6), (EN.Certificate.SharedKeys.v12839, maskMove20), (EN.Certificate.SharedKeys.v13154, maskMove8), (EN.Certificate.SharedKeys.v12346, maskMove21), (EN.Certificate.SharedKeys.v12454, maskMove10), (EN.Certificate.SharedKeys.v12841, maskMove22), (EN.Certificate.SharedKeys.v13156, maskMove12), (EN.Certificate.SharedKeys.v12888, maskMove23), (EN.Certificate.SharedKeys.v13247, maskMove14), (EN.Certificate.SharedKeys.v14499, maskMove24), (EN.Certificate.SharedKeys.v14560, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1076645) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02441, maskMove0), (EN.Certificate.SharedKeys.v06179, maskMove25), (EN.Certificate.SharedKeys.v07340, maskMove9), (EN.Certificate.SharedKeys.v12346, maskMove21), (EN.Certificate.SharedKeys.v12454, maskMove10), (EN.Certificate.SharedKeys.v09629, maskMove26), (EN.Certificate.SharedKeys.v10075, maskMove11), (EN.Certificate.SharedKeys.v12841, maskMove22), (EN.Certificate.SharedKeys.v13156, maskMove12), (EN.Certificate.SharedKeys.v09674, maskMove27), (EN.Certificate.SharedKeys.v10146, maskMove13), (EN.Certificate.SharedKeys.v12888, maskMove23), (EN.Certificate.SharedKeys.v13247, maskMove14), (EN.Certificate.SharedKeys.v12890, maskMove28), (EN.Certificate.SharedKeys.v13249, maskMove15), (EN.Certificate.SharedKeys.v14499, maskMove24), (EN.Certificate.SharedKeys.v14560, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-263075) 33554432, #[(⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02442, maskMove0), (EN.Certificate.SharedKeys.v06177, maskMove29), (EN.Certificate.SharedKeys.v07338, maskMove5), (EN.Certificate.SharedKeys.v09626, maskMove19), (EN.Certificate.SharedKeys.v10072, maskMove6), (EN.Certificate.SharedKeys.v12345, maskMove30), (EN.Certificate.SharedKeys.v12453, maskMove7), (EN.Certificate.SharedKeys.v12839, maskMove20), (EN.Certificate.SharedKeys.v13154, maskMove8), (EN.Certificate.SharedKeys.v09674, maskMove27), (EN.Certificate.SharedKeys.v10146, maskMove13), (EN.Certificate.SharedKeys.v12888, maskMove23), (EN.Certificate.SharedKeys.v13247, maskMove14), (EN.Certificate.SharedKeys.v12890, maskMove28), (EN.Certificate.SharedKeys.v13249, maskMove15), (EN.Certificate.SharedKeys.v14499, maskMove24), (EN.Certificate.SharedKeys.v14560, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1301857) 67108864, #[(⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06093, maskMove31), (EN.Certificate.SharedKeys.v16530, maskMove32), (EN.Certificate.SharedKeys.v17299, maskMove33), (EN.Certificate.SharedKeys.v18637, maskMove34), (EN.Certificate.SharedKeys.v19554, maskMove35), (EN.Certificate.SharedKeys.v18638, maskMove36), (EN.Certificate.SharedKeys.v19556, maskMove37), (EN.Certificate.SharedKeys.v22920, maskMove38), (EN.Certificate.SharedKeys.v23285, maskMove39), (EN.Certificate.SharedKeys.v22121, maskMove40), (EN.Certificate.SharedKeys.v24296, maskMove41), (EN.Certificate.SharedKeys.v25869, maskMove42), (EN.Certificate.SharedKeys.v26777, maskMove43), (EN.Certificate.SharedKeys.v25871, maskMove44), (EN.Certificate.SharedKeys.v26780, maskMove45), (EN.Certificate.SharedKeys.v30460, maskMove46), (EN.Certificate.SharedKeys.v30944, maskMove47), (EN.Certificate.SharedKeys.v25139, maskMove48), (EN.Certificate.SharedKeys.v25193, maskMove49), (EN.Certificate.SharedKeys.v28282, maskMove50), (EN.Certificate.SharedKeys.v28368, maskMove51), (EN.Certificate.SharedKeys.v28283, maskMove52), (EN.Certificate.SharedKeys.v28370, maskMove53), (EN.Certificate.SharedKeys.v31353, maskMove54), (EN.Certificate.SharedKeys.v31703, maskMove55), (EN.Certificate.SharedKeys.v32096, maskMove56), (EN.Certificate.SharedKeys.v32565, maskMove57), (EN.Certificate.SharedKeys.v32683, maskMove58), (EN.Certificate.SharedKeys.v32827, maskMove59), (EN.Certificate.SharedKeys.v32684, maskMove60), (EN.Certificate.SharedKeys.v32828, maskMove61), (EN.Certificate.SharedKeys.v32939, maskMove62), (EN.Certificate.SharedKeys.v33066, maskMove63)]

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
  replayPatternAt 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (234439) 67108864, #[(⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06092, maskMove31), (EN.Certificate.SharedKeys.v16745, maskMove64), (EN.Certificate.SharedKeys.v17299, maskMove33), (EN.Certificate.SharedKeys.v19407, maskMove65), (EN.Certificate.SharedKeys.v19554, maskMove35), (EN.Certificate.SharedKeys.v19408, maskMove66), (EN.Certificate.SharedKeys.v19556, maskMove37), (EN.Certificate.SharedKeys.v23220, maskMove67), (EN.Certificate.SharedKeys.v23285, maskMove39), (EN.Certificate.SharedKeys.v24179, maskMove68), (EN.Certificate.SharedKeys.v24296, maskMove41), (EN.Certificate.SharedKeys.v26545, maskMove69), (EN.Certificate.SharedKeys.v26777, maskMove43), (EN.Certificate.SharedKeys.v26548, maskMove70), (EN.Certificate.SharedKeys.v26780, maskMove45), (EN.Certificate.SharedKeys.v30895, maskMove71), (EN.Certificate.SharedKeys.v30944, maskMove47), (EN.Certificate.SharedKeys.v24563, maskMove72), (EN.Certificate.SharedKeys.v25193, maskMove49), (EN.Certificate.SharedKeys.v27556, maskMove73), (EN.Certificate.SharedKeys.v28368, maskMove51), (EN.Certificate.SharedKeys.v27558, maskMove74), (EN.Certificate.SharedKeys.v28370, maskMove53), (EN.Certificate.SharedKeys.v31654, maskMove75), (EN.Certificate.SharedKeys.v31703, maskMove55), (EN.Certificate.SharedKeys.v32530, maskMove76), (EN.Certificate.SharedKeys.v32565, maskMove57), (EN.Certificate.SharedKeys.v32749, maskMove77), (EN.Certificate.SharedKeys.v32827, maskMove59), (EN.Certificate.SharedKeys.v32750, maskMove78), (EN.Certificate.SharedKeys.v32828, maskMove61), (EN.Certificate.SharedKeys.v32997, maskMove79), (EN.Certificate.SharedKeys.v33066, maskMove63)]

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
  replayPatternAt 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-136101) 16777216, #[(⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06091, maskMove31), (EN.Certificate.SharedKeys.v18389, maskMove80), (EN.Certificate.SharedKeys.v18637, maskMove34), (EN.Certificate.SharedKeys.v19407, maskMove65), (EN.Certificate.SharedKeys.v19554, maskMove35), (EN.Certificate.SharedKeys.v22681, maskMove81), (EN.Certificate.SharedKeys.v22920, maskMove38), (EN.Certificate.SharedKeys.v23220, maskMove67), (EN.Certificate.SharedKeys.v23285, maskMove39), (EN.Certificate.SharedKeys.v25741, maskMove82), (EN.Certificate.SharedKeys.v25869, maskMove42), (EN.Certificate.SharedKeys.v26545, maskMove69), (EN.Certificate.SharedKeys.v26777, maskMove43), (EN.Certificate.SharedKeys.v30420, maskMove83), (EN.Certificate.SharedKeys.v30460, maskMove46), (EN.Certificate.SharedKeys.v30895, maskMove71), (EN.Certificate.SharedKeys.v30944, maskMove47), (EN.Certificate.SharedKeys.v27420, maskMove84), (EN.Certificate.SharedKeys.v28282, maskMove50), (EN.Certificate.SharedKeys.v27556, maskMove73), (EN.Certificate.SharedKeys.v28368, maskMove51), (EN.Certificate.SharedKeys.v31313, maskMove85), (EN.Certificate.SharedKeys.v31353, maskMove54), (EN.Certificate.SharedKeys.v31654, maskMove75), (EN.Certificate.SharedKeys.v31703, maskMove55), (EN.Certificate.SharedKeys.v32617, maskMove86), (EN.Certificate.SharedKeys.v32683, maskMove58), (EN.Certificate.SharedKeys.v32749, maskMove77), (EN.Certificate.SharedKeys.v32827, maskMove59), (EN.Certificate.SharedKeys.v32881, maskMove87), (EN.Certificate.SharedKeys.v32939, maskMove62), (EN.Certificate.SharedKeys.v32997, maskMove79), (EN.Certificate.SharedKeys.v33066, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-433435) 67108864, #[(⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06090, maskMove31), (EN.Certificate.SharedKeys.v18392, maskMove88), (EN.Certificate.SharedKeys.v18638, maskMove36), (EN.Certificate.SharedKeys.v19408, maskMove66), (EN.Certificate.SharedKeys.v19556, maskMove37), (EN.Certificate.SharedKeys.v22681, maskMove81), (EN.Certificate.SharedKeys.v22920, maskMove38), (EN.Certificate.SharedKeys.v23220, maskMove67), (EN.Certificate.SharedKeys.v23285, maskMove39), (EN.Certificate.SharedKeys.v25745, maskMove89), (EN.Certificate.SharedKeys.v25871, maskMove44), (EN.Certificate.SharedKeys.v26548, maskMove70), (EN.Certificate.SharedKeys.v26780, maskMove45), (EN.Certificate.SharedKeys.v30420, maskMove83), (EN.Certificate.SharedKeys.v30460, maskMove46), (EN.Certificate.SharedKeys.v30895, maskMove71), (EN.Certificate.SharedKeys.v30944, maskMove47), (EN.Certificate.SharedKeys.v27421, maskMove90), (EN.Certificate.SharedKeys.v28283, maskMove52), (EN.Certificate.SharedKeys.v27558, maskMove74), (EN.Certificate.SharedKeys.v28370, maskMove53), (EN.Certificate.SharedKeys.v31313, maskMove85), (EN.Certificate.SharedKeys.v31353, maskMove54), (EN.Certificate.SharedKeys.v31654, maskMove75), (EN.Certificate.SharedKeys.v31703, maskMove55), (EN.Certificate.SharedKeys.v32618, maskMove91), (EN.Certificate.SharedKeys.v32684, maskMove60), (EN.Certificate.SharedKeys.v32750, maskMove78), (EN.Certificate.SharedKeys.v32828, maskMove61), (EN.Certificate.SharedKeys.v32881, maskMove87), (EN.Certificate.SharedKeys.v32939, maskMove62), (EN.Certificate.SharedKeys.v32997, maskMove79), (EN.Certificate.SharedKeys.v33066, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-203517) 33554432, #[(⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06089, maskMove31), (EN.Certificate.SharedKeys.v21775, maskMove92), (EN.Certificate.SharedKeys.v22121, maskMove40), (EN.Certificate.SharedKeys.v24179, maskMove68), (EN.Certificate.SharedKeys.v24296, maskMove41), (EN.Certificate.SharedKeys.v25741, maskMove82), (EN.Certificate.SharedKeys.v25869, maskMove42), (EN.Certificate.SharedKeys.v26545, maskMove69), (EN.Certificate.SharedKeys.v26777, maskMove43), (EN.Certificate.SharedKeys.v25745, maskMove89), (EN.Certificate.SharedKeys.v25871, maskMove44), (EN.Certificate.SharedKeys.v26548, maskMove70), (EN.Certificate.SharedKeys.v26780, maskMove45), (EN.Certificate.SharedKeys.v30420, maskMove83), (EN.Certificate.SharedKeys.v30460, maskMove46), (EN.Certificate.SharedKeys.v30895, maskMove71), (EN.Certificate.SharedKeys.v30944, maskMove47), (EN.Certificate.SharedKeys.v32062, maskMove93), (EN.Certificate.SharedKeys.v32096, maskMove56), (EN.Certificate.SharedKeys.v32530, maskMove76), (EN.Certificate.SharedKeys.v32565, maskMove57), (EN.Certificate.SharedKeys.v32617, maskMove86), (EN.Certificate.SharedKeys.v32683, maskMove58), (EN.Certificate.SharedKeys.v32749, maskMove77), (EN.Certificate.SharedKeys.v32827, maskMove59), (EN.Certificate.SharedKeys.v32618, maskMove91), (EN.Certificate.SharedKeys.v32684, maskMove60), (EN.Certificate.SharedKeys.v32750, maskMove78), (EN.Certificate.SharedKeys.v32828, maskMove61), (EN.Certificate.SharedKeys.v32881, maskMove87), (EN.Certificate.SharedKeys.v32939, maskMove62), (EN.Certificate.SharedKeys.v32997, maskMove79), (EN.Certificate.SharedKeys.v33066, maskMove63)]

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
  replayPatternAt 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (343979) 67108864, #[(⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06088, maskMove31), (EN.Certificate.SharedKeys.v24160, maskMove94), (EN.Certificate.SharedKeys.v25139, maskMove48), (EN.Certificate.SharedKeys.v24563, maskMove72), (EN.Certificate.SharedKeys.v25193, maskMove49), (EN.Certificate.SharedKeys.v27420, maskMove84), (EN.Certificate.SharedKeys.v28282, maskMove50), (EN.Certificate.SharedKeys.v27556, maskMove73), (EN.Certificate.SharedKeys.v28368, maskMove51), (EN.Certificate.SharedKeys.v27421, maskMove90), (EN.Certificate.SharedKeys.v28283, maskMove52), (EN.Certificate.SharedKeys.v27558, maskMove74), (EN.Certificate.SharedKeys.v28370, maskMove53), (EN.Certificate.SharedKeys.v31313, maskMove85), (EN.Certificate.SharedKeys.v31353, maskMove54), (EN.Certificate.SharedKeys.v31654, maskMove75), (EN.Certificate.SharedKeys.v31703, maskMove55), (EN.Certificate.SharedKeys.v32062, maskMove93), (EN.Certificate.SharedKeys.v32096, maskMove56), (EN.Certificate.SharedKeys.v32530, maskMove76), (EN.Certificate.SharedKeys.v32565, maskMove57), (EN.Certificate.SharedKeys.v32617, maskMove86), (EN.Certificate.SharedKeys.v32683, maskMove58), (EN.Certificate.SharedKeys.v32749, maskMove77), (EN.Certificate.SharedKeys.v32827, maskMove59), (EN.Certificate.SharedKeys.v32618, maskMove91), (EN.Certificate.SharedKeys.v32684, maskMove60), (EN.Certificate.SharedKeys.v32750, maskMove78), (EN.Certificate.SharedKeys.v32828, maskMove61), (EN.Certificate.SharedKeys.v32881, maskMove87), (EN.Certificate.SharedKeys.v32939, maskMove62), (EN.Certificate.SharedKeys.v32997, maskMove79), (EN.Certificate.SharedKeys.v33066, maskMove63)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-430171) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02451, maskMove0), (EN.Certificate.SharedKeys.v06099, maskMove25), (EN.Certificate.SharedKeys.v07312, maskMove9), (EN.Certificate.SharedKeys.v12381, maskMove21), (EN.Certificate.SharedKeys.v12479, maskMove10), (EN.Certificate.SharedKeys.v09636, maskMove95), (EN.Certificate.SharedKeys.v10082, maskMove96), (EN.Certificate.SharedKeys.v12883, maskMove22), (EN.Certificate.SharedKeys.v13242, maskMove12), (EN.Certificate.SharedKeys.v09636, maskMove97), (EN.Certificate.SharedKeys.v10082, maskMove98), (EN.Certificate.SharedKeys.v12883, maskMove23), (EN.Certificate.SharedKeys.v13242, maskMove14), (EN.Certificate.SharedKeys.v12847, maskMove28), (EN.Certificate.SharedKeys.v13162, maskMove15), (EN.Certificate.SharedKeys.v14503, maskMove24), (EN.Certificate.SharedKeys.v14564, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (187295) 33554432, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02458, maskMove0), (EN.Certificate.SharedKeys.v04865, maskMove1), (EN.Certificate.SharedKeys.v07310, maskMove2), (EN.Certificate.SharedKeys.v07333, maskMove3), (EN.Certificate.SharedKeys.v10078, maskMove4), (EN.Certificate.SharedKeys.v07333, maskMove5), (EN.Certificate.SharedKeys.v10078, maskMove6), (EN.Certificate.SharedKeys.v12457, maskMove7), (EN.Certificate.SharedKeys.v13159, maskMove8), (EN.Certificate.SharedKeys.v07312, maskMove9), (EN.Certificate.SharedKeys.v12479, maskMove10), (EN.Certificate.SharedKeys.v10082, maskMove96), (EN.Certificate.SharedKeys.v13242, maskMove12), (EN.Certificate.SharedKeys.v10082, maskMove98), (EN.Certificate.SharedKeys.v13242, maskMove14), (EN.Certificate.SharedKeys.v13162, maskMove15), (EN.Certificate.SharedKeys.v14564, maskMove16)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-162103) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02453, maskMove99), (EN.Certificate.SharedKeys.v06172, maskMove100), (EN.Certificate.SharedKeys.v07333, maskMove3), (EN.Certificate.SharedKeys.v09632, maskMove18), (EN.Certificate.SharedKeys.v10078, maskMove4), (EN.Certificate.SharedKeys.v12349, maskMove30), (EN.Certificate.SharedKeys.v12457, maskMove7), (EN.Certificate.SharedKeys.v12844, maskMove20), (EN.Certificate.SharedKeys.v13159, maskMove8), (EN.Certificate.SharedKeys.v09636, maskMove95), (EN.Certificate.SharedKeys.v10082, maskMove96), (EN.Certificate.SharedKeys.v12883, maskMove22), (EN.Certificate.SharedKeys.v13242, maskMove12), (EN.Certificate.SharedKeys.v12847, maskMove28), (EN.Certificate.SharedKeys.v13162, maskMove15), (EN.Certificate.SharedKeys.v14503, maskMove24), (EN.Certificate.SharedKeys.v14564, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-162103) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1626747) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02456, maskMove0), (EN.Certificate.SharedKeys.v06096, maskMove17), (EN.Certificate.SharedKeys.v07310, maskMove2), (EN.Certificate.SharedKeys.v09632, maskMove18), (EN.Certificate.SharedKeys.v10078, maskMove4), (EN.Certificate.SharedKeys.v09632, maskMove19), (EN.Certificate.SharedKeys.v10078, maskMove6), (EN.Certificate.SharedKeys.v12844, maskMove20), (EN.Certificate.SharedKeys.v13159, maskMove8), (EN.Certificate.SharedKeys.v12381, maskMove21), (EN.Certificate.SharedKeys.v12479, maskMove10), (EN.Certificate.SharedKeys.v12883, maskMove22), (EN.Certificate.SharedKeys.v13242, maskMove12), (EN.Certificate.SharedKeys.v12883, maskMove23), (EN.Certificate.SharedKeys.v13242, maskMove14), (EN.Certificate.SharedKeys.v14503, maskMove24), (EN.Certificate.SharedKeys.v14564, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-407561) 67108864, #[(⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06099, maskMove31), (EN.Certificate.SharedKeys.v16531, maskMove32), (EN.Certificate.SharedKeys.v17300, maskMove33), (EN.Certificate.SharedKeys.v18639, maskMove34), (EN.Certificate.SharedKeys.v19557, maskMove35), (EN.Certificate.SharedKeys.v18639, maskMove36), (EN.Certificate.SharedKeys.v19557, maskMove37), (EN.Certificate.SharedKeys.v22921, maskMove38), (EN.Certificate.SharedKeys.v23286, maskMove39), (EN.Certificate.SharedKeys.v22119, maskMove40), (EN.Certificate.SharedKeys.v24297, maskMove41), (EN.Certificate.SharedKeys.v25870, maskMove42), (EN.Certificate.SharedKeys.v26779, maskMove43), (EN.Certificate.SharedKeys.v25870, maskMove44), (EN.Certificate.SharedKeys.v26779, maskMove45), (EN.Certificate.SharedKeys.v30461, maskMove46), (EN.Certificate.SharedKeys.v30945, maskMove47), (EN.Certificate.SharedKeys.v25140, maskMove48), (EN.Certificate.SharedKeys.v25195, maskMove49), (EN.Certificate.SharedKeys.v28284, maskMove50), (EN.Certificate.SharedKeys.v28371, maskMove51), (EN.Certificate.SharedKeys.v28284, maskMove52), (EN.Certificate.SharedKeys.v28371, maskMove53), (EN.Certificate.SharedKeys.v31354, maskMove54), (EN.Certificate.SharedKeys.v31704, maskMove55), (EN.Certificate.SharedKeys.v32097, maskMove56), (EN.Certificate.SharedKeys.v32566, maskMove57), (EN.Certificate.SharedKeys.v32685, maskMove58), (EN.Certificate.SharedKeys.v32829, maskMove59), (EN.Certificate.SharedKeys.v32685, maskMove60), (EN.Certificate.SharedKeys.v32829, maskMove61), (EN.Certificate.SharedKeys.v32940, maskMove62), (EN.Certificate.SharedKeys.v33067, maskMove63)]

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

end EN.Certificate.ReplayDegreeRows.Rows06864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06880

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
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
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
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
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
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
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
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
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
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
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
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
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
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-206001) 16777216, #[(⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06098, maskMove0), (EN.Certificate.SharedKeys.v16746, maskMove1), (EN.Certificate.SharedKeys.v17300, maskMove2), (EN.Certificate.SharedKeys.v19409, maskMove3), (EN.Certificate.SharedKeys.v19557, maskMove4), (EN.Certificate.SharedKeys.v19409, maskMove5), (EN.Certificate.SharedKeys.v19557, maskMove6), (EN.Certificate.SharedKeys.v23221, maskMove7), (EN.Certificate.SharedKeys.v23286, maskMove8), (EN.Certificate.SharedKeys.v24178, maskMove9), (EN.Certificate.SharedKeys.v24297, maskMove10), (EN.Certificate.SharedKeys.v26547, maskMove11), (EN.Certificate.SharedKeys.v26779, maskMove12), (EN.Certificate.SharedKeys.v26547, maskMove13), (EN.Certificate.SharedKeys.v26779, maskMove14), (EN.Certificate.SharedKeys.v30896, maskMove15), (EN.Certificate.SharedKeys.v30945, maskMove16), (EN.Certificate.SharedKeys.v24565, maskMove17), (EN.Certificate.SharedKeys.v25195, maskMove18), (EN.Certificate.SharedKeys.v27559, maskMove19), (EN.Certificate.SharedKeys.v28371, maskMove20), (EN.Certificate.SharedKeys.v27559, maskMove21), (EN.Certificate.SharedKeys.v28371, maskMove22), (EN.Certificate.SharedKeys.v31655, maskMove23), (EN.Certificate.SharedKeys.v31704, maskMove24), (EN.Certificate.SharedKeys.v32531, maskMove25), (EN.Certificate.SharedKeys.v32566, maskMove26), (EN.Certificate.SharedKeys.v32751, maskMove27), (EN.Certificate.SharedKeys.v32829, maskMove28), (EN.Certificate.SharedKeys.v32751, maskMove29), (EN.Certificate.SharedKeys.v32829, maskMove30), (EN.Certificate.SharedKeys.v32998, maskMove31), (EN.Certificate.SharedKeys.v33067, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-143001) 67108864, #[(⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06097, maskMove33), (EN.Certificate.SharedKeys.v18393, maskMove34), (EN.Certificate.SharedKeys.v18639, maskMove35), (EN.Certificate.SharedKeys.v19409, maskMove3), (EN.Certificate.SharedKeys.v19557, maskMove4), (EN.Certificate.SharedKeys.v22682, maskMove36), (EN.Certificate.SharedKeys.v22921, maskMove37), (EN.Certificate.SharedKeys.v23221, maskMove7), (EN.Certificate.SharedKeys.v23286, maskMove8), (EN.Certificate.SharedKeys.v25744, maskMove38), (EN.Certificate.SharedKeys.v25870, maskMove39), (EN.Certificate.SharedKeys.v26547, maskMove11), (EN.Certificate.SharedKeys.v26779, maskMove12), (EN.Certificate.SharedKeys.v30421, maskMove40), (EN.Certificate.SharedKeys.v30461, maskMove41), (EN.Certificate.SharedKeys.v30896, maskMove15), (EN.Certificate.SharedKeys.v30945, maskMove16), (EN.Certificate.SharedKeys.v27422, maskMove42), (EN.Certificate.SharedKeys.v28284, maskMove43), (EN.Certificate.SharedKeys.v27559, maskMove19), (EN.Certificate.SharedKeys.v28371, maskMove20), (EN.Certificate.SharedKeys.v31314, maskMove44), (EN.Certificate.SharedKeys.v31354, maskMove45), (EN.Certificate.SharedKeys.v31655, maskMove23), (EN.Certificate.SharedKeys.v31704, maskMove24), (EN.Certificate.SharedKeys.v32619, maskMove46), (EN.Certificate.SharedKeys.v32685, maskMove47), (EN.Certificate.SharedKeys.v32751, maskMove27), (EN.Certificate.SharedKeys.v32829, maskMove28), (EN.Certificate.SharedKeys.v32882, maskMove48), (EN.Certificate.SharedKeys.v32940, maskMove49), (EN.Certificate.SharedKeys.v32998, maskMove31), (EN.Certificate.SharedKeys.v33067, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-143001) 67108864, #[(⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1000177) 67108864, #[(⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06096, maskMove0), (EN.Certificate.SharedKeys.v21773, maskMove50), (EN.Certificate.SharedKeys.v22119, maskMove51), (EN.Certificate.SharedKeys.v24178, maskMove9), (EN.Certificate.SharedKeys.v24297, maskMove10), (EN.Certificate.SharedKeys.v25744, maskMove38), (EN.Certificate.SharedKeys.v25870, maskMove39), (EN.Certificate.SharedKeys.v26547, maskMove11), (EN.Certificate.SharedKeys.v26779, maskMove12), (EN.Certificate.SharedKeys.v25744, maskMove52), (EN.Certificate.SharedKeys.v25870, maskMove53), (EN.Certificate.SharedKeys.v26547, maskMove13), (EN.Certificate.SharedKeys.v26779, maskMove14), (EN.Certificate.SharedKeys.v30421, maskMove40), (EN.Certificate.SharedKeys.v30461, maskMove41), (EN.Certificate.SharedKeys.v30896, maskMove15), (EN.Certificate.SharedKeys.v30945, maskMove16), (EN.Certificate.SharedKeys.v32063, maskMove54), (EN.Certificate.SharedKeys.v32097, maskMove55), (EN.Certificate.SharedKeys.v32531, maskMove25), (EN.Certificate.SharedKeys.v32566, maskMove26), (EN.Certificate.SharedKeys.v32619, maskMove46), (EN.Certificate.SharedKeys.v32685, maskMove47), (EN.Certificate.SharedKeys.v32751, maskMove27), (EN.Certificate.SharedKeys.v32829, maskMove28), (EN.Certificate.SharedKeys.v32619, maskMove56), (EN.Certificate.SharedKeys.v32685, maskMove57), (EN.Certificate.SharedKeys.v32751, maskMove29), (EN.Certificate.SharedKeys.v32829, maskMove30), (EN.Certificate.SharedKeys.v32882, maskMove48), (EN.Certificate.SharedKeys.v32940, maskMove49), (EN.Certificate.SharedKeys.v32998, maskMove31), (EN.Certificate.SharedKeys.v33067, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-734023) 33554432, #[(⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06095, maskMove0), (EN.Certificate.SharedKeys.v24161, maskMove58), (EN.Certificate.SharedKeys.v25140, maskMove59), (EN.Certificate.SharedKeys.v24565, maskMove17), (EN.Certificate.SharedKeys.v25195, maskMove18), (EN.Certificate.SharedKeys.v27422, maskMove42), (EN.Certificate.SharedKeys.v28284, maskMove43), (EN.Certificate.SharedKeys.v27559, maskMove19), (EN.Certificate.SharedKeys.v28371, maskMove20), (EN.Certificate.SharedKeys.v27422, maskMove60), (EN.Certificate.SharedKeys.v28284, maskMove61), (EN.Certificate.SharedKeys.v27559, maskMove21), (EN.Certificate.SharedKeys.v28371, maskMove22), (EN.Certificate.SharedKeys.v31314, maskMove44), (EN.Certificate.SharedKeys.v31354, maskMove45), (EN.Certificate.SharedKeys.v31655, maskMove23), (EN.Certificate.SharedKeys.v31704, maskMove24), (EN.Certificate.SharedKeys.v32063, maskMove54), (EN.Certificate.SharedKeys.v32097, maskMove55), (EN.Certificate.SharedKeys.v32531, maskMove25), (EN.Certificate.SharedKeys.v32566, maskMove26), (EN.Certificate.SharedKeys.v32619, maskMove46), (EN.Certificate.SharedKeys.v32685, maskMove47), (EN.Certificate.SharedKeys.v32751, maskMove27), (EN.Certificate.SharedKeys.v32829, maskMove28), (EN.Certificate.SharedKeys.v32619, maskMove56), (EN.Certificate.SharedKeys.v32685, maskMove57), (EN.Certificate.SharedKeys.v32751, maskMove29), (EN.Certificate.SharedKeys.v32829, maskMove30), (EN.Certificate.SharedKeys.v32882, maskMove48), (EN.Certificate.SharedKeys.v32940, maskMove49), (EN.Certificate.SharedKeys.v32998, maskMove31), (EN.Certificate.SharedKeys.v33067, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3409121) 33554432, #[(⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02487, maskMove62), (EN.Certificate.SharedKeys.v06105, maskMove63), (EN.Certificate.SharedKeys.v07323, maskMove64), (EN.Certificate.SharedKeys.v09664, maskMove65), (EN.Certificate.SharedKeys.v10110, maskMove66), (EN.Certificate.SharedKeys.v09664, maskMove67), (EN.Certificate.SharedKeys.v10110, maskMove68), (EN.Certificate.SharedKeys.v12872, maskMove69), (EN.Certificate.SharedKeys.v13187, maskMove70), (EN.Certificate.SharedKeys.v12387, maskMove71), (EN.Certificate.SharedKeys.v12484, maskMove72), (EN.Certificate.SharedKeys.v12904, maskMove73), (EN.Certificate.SharedKeys.v13263, maskMove74), (EN.Certificate.SharedKeys.v12904, maskMove75), (EN.Certificate.SharedKeys.v13263, maskMove76), (EN.Certificate.SharedKeys.v14529, maskMove77), (EN.Certificate.SharedKeys.v14590, maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2742301) 67108864, #[(⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02491, maskMove62), (EN.Certificate.SharedKeys.v04884, maskMove79), (EN.Certificate.SharedKeys.v07323, maskMove64), (EN.Certificate.SharedKeys.v07347, maskMove80), (EN.Certificate.SharedKeys.v10110, maskMove66), (EN.Certificate.SharedKeys.v07347, maskMove81), (EN.Certificate.SharedKeys.v10110, maskMove68), (EN.Certificate.SharedKeys.v12469, maskMove82), (EN.Certificate.SharedKeys.v13187, maskMove70), (EN.Certificate.SharedKeys.v07381, maskMove83), (EN.Certificate.SharedKeys.v12484, maskMove72), (EN.Certificate.SharedKeys.v10159, maskMove84), (EN.Certificate.SharedKeys.v13263, maskMove74), (EN.Certificate.SharedKeys.v10159, maskMove85), (EN.Certificate.SharedKeys.v13263, maskMove76), (EN.Certificate.SharedKeys.v13314, maskMove86), (EN.Certificate.SharedKeys.v14590, maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-528103) 33554432, #[(⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02486, maskMove87), (EN.Certificate.SharedKeys.v06122, maskMove88), (EN.Certificate.SharedKeys.v07347, maskMove80), (EN.Certificate.SharedKeys.v09664, maskMove65), (EN.Certificate.SharedKeys.v10110, maskMove66), (EN.Certificate.SharedKeys.v12363, maskMove89), (EN.Certificate.SharedKeys.v12469, maskMove82), (EN.Certificate.SharedKeys.v12872, maskMove69), (EN.Certificate.SharedKeys.v13187, maskMove70), (EN.Certificate.SharedKeys.v09687, maskMove90), (EN.Certificate.SharedKeys.v10159, maskMove84), (EN.Certificate.SharedKeys.v12904, maskMove73), (EN.Certificate.SharedKeys.v13263, maskMove74), (EN.Certificate.SharedKeys.v12955, maskMove91), (EN.Certificate.SharedKeys.v13314, maskMove86), (EN.Certificate.SharedKeys.v14529, maskMove77), (EN.Certificate.SharedKeys.v14590, maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-528103) 33554432, #[(⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-737089) 16777216, #[(⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02485, maskMove62), (EN.Certificate.SharedKeys.v06197, maskMove92), (EN.Certificate.SharedKeys.v07381, maskMove83), (EN.Certificate.SharedKeys.v12387, maskMove71), (EN.Certificate.SharedKeys.v12484, maskMove72), (EN.Certificate.SharedKeys.v09687, maskMove90), (EN.Certificate.SharedKeys.v10159, maskMove84), (EN.Certificate.SharedKeys.v12904, maskMove73), (EN.Certificate.SharedKeys.v13263, maskMove74), (EN.Certificate.SharedKeys.v09687, maskMove93), (EN.Certificate.SharedKeys.v10159, maskMove85), (EN.Certificate.SharedKeys.v12904, maskMove75), (EN.Certificate.SharedKeys.v13263, maskMove76), (EN.Certificate.SharedKeys.v12955, maskMove91), (EN.Certificate.SharedKeys.v13314, maskMove86), (EN.Certificate.SharedKeys.v14529, maskMove77), (EN.Certificate.SharedKeys.v14590, maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1035875) 67108864, #[(⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06105, maskMove0), (EN.Certificate.SharedKeys.v16532, maskMove94), (EN.Certificate.SharedKeys.v17301, maskMove2), (EN.Certificate.SharedKeys.v18640, maskMove35), (EN.Certificate.SharedKeys.v19559, maskMove4), (EN.Certificate.SharedKeys.v18640, maskMove95), (EN.Certificate.SharedKeys.v19559, maskMove6), (EN.Certificate.SharedKeys.v22922, maskMove37), (EN.Certificate.SharedKeys.v23288, maskMove8), (EN.Certificate.SharedKeys.v22122, maskMove51), (EN.Certificate.SharedKeys.v24298, maskMove10), (EN.Certificate.SharedKeys.v25873, maskMove39), (EN.Certificate.SharedKeys.v26782, maskMove12), (EN.Certificate.SharedKeys.v25873, maskMove53), (EN.Certificate.SharedKeys.v26782, maskMove14), (EN.Certificate.SharedKeys.v30464, maskMove41), (EN.Certificate.SharedKeys.v30948, maskMove16), (EN.Certificate.SharedKeys.v25141, maskMove59), (EN.Certificate.SharedKeys.v25199, maskMove18), (EN.Certificate.SharedKeys.v28286, maskMove43), (EN.Certificate.SharedKeys.v28376, maskMove20), (EN.Certificate.SharedKeys.v28286, maskMove61), (EN.Certificate.SharedKeys.v28376, maskMove22), (EN.Certificate.SharedKeys.v31357, maskMove45), (EN.Certificate.SharedKeys.v31707, maskMove24), (EN.Certificate.SharedKeys.v32098, maskMove55), (EN.Certificate.SharedKeys.v32567, maskMove26), (EN.Certificate.SharedKeys.v32686, maskMove47), (EN.Certificate.SharedKeys.v32830, maskMove28), (EN.Certificate.SharedKeys.v32686, maskMove57), (EN.Certificate.SharedKeys.v32830, maskMove30), (EN.Certificate.SharedKeys.v32941, maskMove49), (EN.Certificate.SharedKeys.v33068, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-70559) 4194304, #[(⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06104, maskMove0), (EN.Certificate.SharedKeys.v16750, maskMove1), (EN.Certificate.SharedKeys.v17301, maskMove2), (EN.Certificate.SharedKeys.v19410, maskMove3), (EN.Certificate.SharedKeys.v19559, maskMove4), (EN.Certificate.SharedKeys.v19410, maskMove5), (EN.Certificate.SharedKeys.v19559, maskMove6), (EN.Certificate.SharedKeys.v23222, maskMove7), (EN.Certificate.SharedKeys.v23288, maskMove8), (EN.Certificate.SharedKeys.v24182, maskMove9), (EN.Certificate.SharedKeys.v24298, maskMove10), (EN.Certificate.SharedKeys.v26550, maskMove11), (EN.Certificate.SharedKeys.v26782, maskMove12), (EN.Certificate.SharedKeys.v26550, maskMove13), (EN.Certificate.SharedKeys.v26782, maskMove14), (EN.Certificate.SharedKeys.v30899, maskMove15), (EN.Certificate.SharedKeys.v30948, maskMove16), (EN.Certificate.SharedKeys.v24569, maskMove17), (EN.Certificate.SharedKeys.v25199, maskMove18), (EN.Certificate.SharedKeys.v27563, maskMove19), (EN.Certificate.SharedKeys.v28376, maskMove20), (EN.Certificate.SharedKeys.v27563, maskMove21), (EN.Certificate.SharedKeys.v28376, maskMove22), (EN.Certificate.SharedKeys.v31658, maskMove23), (EN.Certificate.SharedKeys.v31707, maskMove24), (EN.Certificate.SharedKeys.v32532, maskMove25), (EN.Certificate.SharedKeys.v32567, maskMove26), (EN.Certificate.SharedKeys.v32752, maskMove27), (EN.Certificate.SharedKeys.v32830, maskMove28), (EN.Certificate.SharedKeys.v32752, maskMove29), (EN.Certificate.SharedKeys.v32830, maskMove30), (EN.Certificate.SharedKeys.v32999, maskMove31), (EN.Certificate.SharedKeys.v33068, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-713365) 67108864, #[(⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06103, maskMove33), (EN.Certificate.SharedKeys.v18390, maskMove34), (EN.Certificate.SharedKeys.v18640, maskMove35), (EN.Certificate.SharedKeys.v19410, maskMove3), (EN.Certificate.SharedKeys.v19559, maskMove4), (EN.Certificate.SharedKeys.v22683, maskMove36), (EN.Certificate.SharedKeys.v22922, maskMove37), (EN.Certificate.SharedKeys.v23222, maskMove7), (EN.Certificate.SharedKeys.v23288, maskMove8), (EN.Certificate.SharedKeys.v25743, maskMove38), (EN.Certificate.SharedKeys.v25873, maskMove39), (EN.Certificate.SharedKeys.v26550, maskMove11), (EN.Certificate.SharedKeys.v26782, maskMove12), (EN.Certificate.SharedKeys.v30424, maskMove40), (EN.Certificate.SharedKeys.v30464, maskMove41), (EN.Certificate.SharedKeys.v30899, maskMove15), (EN.Certificate.SharedKeys.v30948, maskMove16), (EN.Certificate.SharedKeys.v27426, maskMove42), (EN.Certificate.SharedKeys.v28286, maskMove43), (EN.Certificate.SharedKeys.v27563, maskMove19), (EN.Certificate.SharedKeys.v28376, maskMove20), (EN.Certificate.SharedKeys.v31317, maskMove44), (EN.Certificate.SharedKeys.v31357, maskMove45), (EN.Certificate.SharedKeys.v31658, maskMove23), (EN.Certificate.SharedKeys.v31707, maskMove24), (EN.Certificate.SharedKeys.v32620, maskMove46), (EN.Certificate.SharedKeys.v32686, maskMove47), (EN.Certificate.SharedKeys.v32752, maskMove27), (EN.Certificate.SharedKeys.v32830, maskMove28), (EN.Certificate.SharedKeys.v32883, maskMove48), (EN.Certificate.SharedKeys.v32941, maskMove49), (EN.Certificate.SharedKeys.v32999, maskMove31), (EN.Certificate.SharedKeys.v33068, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-713365) 67108864, #[(⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-188529) 8388608, #[(⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06102, maskMove0), (EN.Certificate.SharedKeys.v21776, maskMove50), (EN.Certificate.SharedKeys.v22122, maskMove51), (EN.Certificate.SharedKeys.v24182, maskMove9), (EN.Certificate.SharedKeys.v24298, maskMove10), (EN.Certificate.SharedKeys.v25743, maskMove38), (EN.Certificate.SharedKeys.v25873, maskMove39), (EN.Certificate.SharedKeys.v26550, maskMove11), (EN.Certificate.SharedKeys.v26782, maskMove12), (EN.Certificate.SharedKeys.v25743, maskMove52), (EN.Certificate.SharedKeys.v25873, maskMove53), (EN.Certificate.SharedKeys.v26550, maskMove13), (EN.Certificate.SharedKeys.v26782, maskMove14), (EN.Certificate.SharedKeys.v30424, maskMove40), (EN.Certificate.SharedKeys.v30464, maskMove41), (EN.Certificate.SharedKeys.v30899, maskMove15), (EN.Certificate.SharedKeys.v30948, maskMove16), (EN.Certificate.SharedKeys.v32064, maskMove96), (EN.Certificate.SharedKeys.v32098, maskMove55), (EN.Certificate.SharedKeys.v32532, maskMove25), (EN.Certificate.SharedKeys.v32567, maskMove26), (EN.Certificate.SharedKeys.v32620, maskMove46), (EN.Certificate.SharedKeys.v32686, maskMove47), (EN.Certificate.SharedKeys.v32752, maskMove27), (EN.Certificate.SharedKeys.v32830, maskMove28), (EN.Certificate.SharedKeys.v32620, maskMove56), (EN.Certificate.SharedKeys.v32686, maskMove57), (EN.Certificate.SharedKeys.v32752, maskMove29), (EN.Certificate.SharedKeys.v32830, maskMove30), (EN.Certificate.SharedKeys.v32883, maskMove48), (EN.Certificate.SharedKeys.v32941, maskMove49), (EN.Certificate.SharedKeys.v32999, maskMove31), (EN.Certificate.SharedKeys.v33068, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-926155) 67108864, #[(⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06101, maskMove0), (EN.Certificate.SharedKeys.v24163, maskMove58), (EN.Certificate.SharedKeys.v25141, maskMove59), (EN.Certificate.SharedKeys.v24569, maskMove17), (EN.Certificate.SharedKeys.v25199, maskMove18), (EN.Certificate.SharedKeys.v27426, maskMove42), (EN.Certificate.SharedKeys.v28286, maskMove43), (EN.Certificate.SharedKeys.v27563, maskMove19), (EN.Certificate.SharedKeys.v28376, maskMove20), (EN.Certificate.SharedKeys.v27426, maskMove60), (EN.Certificate.SharedKeys.v28286, maskMove61), (EN.Certificate.SharedKeys.v27563, maskMove21), (EN.Certificate.SharedKeys.v28376, maskMove22), (EN.Certificate.SharedKeys.v31317, maskMove44), (EN.Certificate.SharedKeys.v31357, maskMove45), (EN.Certificate.SharedKeys.v31658, maskMove23), (EN.Certificate.SharedKeys.v31707, maskMove24), (EN.Certificate.SharedKeys.v32064, maskMove96), (EN.Certificate.SharedKeys.v32098, maskMove55), (EN.Certificate.SharedKeys.v32532, maskMove25), (EN.Certificate.SharedKeys.v32567, maskMove26), (EN.Certificate.SharedKeys.v32620, maskMove46), (EN.Certificate.SharedKeys.v32686, maskMove47), (EN.Certificate.SharedKeys.v32752, maskMove27), (EN.Certificate.SharedKeys.v32830, maskMove28), (EN.Certificate.SharedKeys.v32620, maskMove56), (EN.Certificate.SharedKeys.v32686, maskMove57), (EN.Certificate.SharedKeys.v32752, maskMove29), (EN.Certificate.SharedKeys.v32830, maskMove30), (EN.Certificate.SharedKeys.v32883, maskMove48), (EN.Certificate.SharedKeys.v32941, maskMove49), (EN.Certificate.SharedKeys.v32999, maskMove31), (EN.Certificate.SharedKeys.v33068, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06896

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
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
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
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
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
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-748805) 16777216, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02495, maskMove0), (EN.Certificate.SharedKeys.v06111, maskMove1), (EN.Certificate.SharedKeys.v07389, maskMove2), (EN.Certificate.SharedKeys.v12426, maskMove3), (EN.Certificate.SharedKeys.v12509, maskMove4), (EN.Certificate.SharedKeys.v09737, maskMove5), (EN.Certificate.SharedKeys.v10209, maskMove6), (EN.Certificate.SharedKeys.v13026, maskMove7), (EN.Certificate.SharedKeys.v13385, maskMove8), (EN.Certificate.SharedKeys.v09737, maskMove9), (EN.Certificate.SharedKeys.v10209, maskMove10), (EN.Certificate.SharedKeys.v13026, maskMove11), (EN.Certificate.SharedKeys.v13385, maskMove12), (EN.Certificate.SharedKeys.v12989, maskMove13), (EN.Certificate.SharedKeys.v13348, maskMove14), (EN.Certificate.SharedKeys.v14533, maskMove15), (EN.Certificate.SharedKeys.v14594, maskMove16)]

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
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-24969) 4194304, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02502, maskMove0), (EN.Certificate.SharedKeys.v04897, maskMove17), (EN.Certificate.SharedKeys.v07387, maskMove18), (EN.Certificate.SharedKeys.v07404, maskMove19), (EN.Certificate.SharedKeys.v10205, maskMove20), (EN.Certificate.SharedKeys.v07404, maskMove21), (EN.Certificate.SharedKeys.v10205, maskMove22), (EN.Certificate.SharedKeys.v12498, maskMove23), (EN.Certificate.SharedKeys.v13345, maskMove24), (EN.Certificate.SharedKeys.v07389, maskMove2), (EN.Certificate.SharedKeys.v12509, maskMove4), (EN.Certificate.SharedKeys.v10209, maskMove6), (EN.Certificate.SharedKeys.v13385, maskMove8), (EN.Certificate.SharedKeys.v10209, maskMove10), (EN.Certificate.SharedKeys.v13385, maskMove12), (EN.Certificate.SharedKeys.v13348, maskMove14), (EN.Certificate.SharedKeys.v14594, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-743103) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02497, maskMove25), (EN.Certificate.SharedKeys.v06204, maskMove26), (EN.Certificate.SharedKeys.v07404, maskMove19), (EN.Certificate.SharedKeys.v09733, maskMove27), (EN.Certificate.SharedKeys.v10205, maskMove20), (EN.Certificate.SharedKeys.v12408, maskMove28), (EN.Certificate.SharedKeys.v12498, maskMove23), (EN.Certificate.SharedKeys.v12986, maskMove29), (EN.Certificate.SharedKeys.v13345, maskMove24), (EN.Certificate.SharedKeys.v09737, maskMove5), (EN.Certificate.SharedKeys.v10209, maskMove6), (EN.Certificate.SharedKeys.v13026, maskMove7), (EN.Certificate.SharedKeys.v13385, maskMove8), (EN.Certificate.SharedKeys.v12989, maskMove13), (EN.Certificate.SharedKeys.v13348, maskMove14), (EN.Certificate.SharedKeys.v14533, maskMove15), (EN.Certificate.SharedKeys.v14594, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-743103) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-666239) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02500, maskMove0), (EN.Certificate.SharedKeys.v06108, maskMove30), (EN.Certificate.SharedKeys.v07387, maskMove18), (EN.Certificate.SharedKeys.v09733, maskMove27), (EN.Certificate.SharedKeys.v10205, maskMove20), (EN.Certificate.SharedKeys.v09733, maskMove31), (EN.Certificate.SharedKeys.v10205, maskMove22), (EN.Certificate.SharedKeys.v12986, maskMove29), (EN.Certificate.SharedKeys.v13345, maskMove24), (EN.Certificate.SharedKeys.v12426, maskMove3), (EN.Certificate.SharedKeys.v12509, maskMove4), (EN.Certificate.SharedKeys.v13026, maskMove7), (EN.Certificate.SharedKeys.v13385, maskMove8), (EN.Certificate.SharedKeys.v13026, maskMove11), (EN.Certificate.SharedKeys.v13385, maskMove12), (EN.Certificate.SharedKeys.v14533, maskMove15), (EN.Certificate.SharedKeys.v14594, maskMove16)]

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
  replayPatternAt 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2701915) 67108864, #[(⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06111, maskMove32), (EN.Certificate.SharedKeys.v16533, maskMove33), (EN.Certificate.SharedKeys.v17302, maskMove34), (EN.Certificate.SharedKeys.v18650, maskMove35), (EN.Certificate.SharedKeys.v19569, maskMove36), (EN.Certificate.SharedKeys.v18650, maskMove37), (EN.Certificate.SharedKeys.v19569, maskMove38), (EN.Certificate.SharedKeys.v22931, maskMove39), (EN.Certificate.SharedKeys.v23297, maskMove40), (EN.Certificate.SharedKeys.v22108, maskMove41), (EN.Certificate.SharedKeys.v24300, maskMove42), (EN.Certificate.SharedKeys.v25884, maskMove43), (EN.Certificate.SharedKeys.v26794, maskMove44), (EN.Certificate.SharedKeys.v25884, maskMove45), (EN.Certificate.SharedKeys.v26794, maskMove46), (EN.Certificate.SharedKeys.v30465, maskMove47), (EN.Certificate.SharedKeys.v30949, maskMove48), (EN.Certificate.SharedKeys.v25149, maskMove49), (EN.Certificate.SharedKeys.v25232, maskMove50), (EN.Certificate.SharedKeys.v28303, maskMove51), (EN.Certificate.SharedKeys.v28423, maskMove52), (EN.Certificate.SharedKeys.v28303, maskMove53), (EN.Certificate.SharedKeys.v28423, maskMove54), (EN.Certificate.SharedKeys.v31358, maskMove55), (EN.Certificate.SharedKeys.v31708, maskMove56), (EN.Certificate.SharedKeys.v32099, maskMove57), (EN.Certificate.SharedKeys.v32568, maskMove58), (EN.Certificate.SharedKeys.v32687, maskMove59), (EN.Certificate.SharedKeys.v32831, maskMove60), (EN.Certificate.SharedKeys.v32687, maskMove61), (EN.Certificate.SharedKeys.v32831, maskMove62), (EN.Certificate.SharedKeys.v32942, maskMove63), (EN.Certificate.SharedKeys.v33069, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-7641) 2097152, #[(⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06110, maskMove32), (EN.Certificate.SharedKeys.v16767, maskMove65), (EN.Certificate.SharedKeys.v17302, maskMove34), (EN.Certificate.SharedKeys.v19411, maskMove66), (EN.Certificate.SharedKeys.v19569, maskMove36), (EN.Certificate.SharedKeys.v19411, maskMove67), (EN.Certificate.SharedKeys.v19569, maskMove38), (EN.Certificate.SharedKeys.v23223, maskMove68), (EN.Certificate.SharedKeys.v23297, maskMove40), (EN.Certificate.SharedKeys.v24183, maskMove69), (EN.Certificate.SharedKeys.v24300, maskMove42), (EN.Certificate.SharedKeys.v26552, maskMove70), (EN.Certificate.SharedKeys.v26794, maskMove44), (EN.Certificate.SharedKeys.v26552, maskMove71), (EN.Certificate.SharedKeys.v26794, maskMove46), (EN.Certificate.SharedKeys.v30900, maskMove72), (EN.Certificate.SharedKeys.v30949, maskMove48), (EN.Certificate.SharedKeys.v24593, maskMove73), (EN.Certificate.SharedKeys.v25232, maskMove50), (EN.Certificate.SharedKeys.v27600, maskMove74), (EN.Certificate.SharedKeys.v28423, maskMove52), (EN.Certificate.SharedKeys.v27600, maskMove75), (EN.Certificate.SharedKeys.v28423, maskMove54), (EN.Certificate.SharedKeys.v31667, maskMove76), (EN.Certificate.SharedKeys.v31708, maskMove56), (EN.Certificate.SharedKeys.v32533, maskMove77), (EN.Certificate.SharedKeys.v32568, maskMove58), (EN.Certificate.SharedKeys.v32753, maskMove78), (EN.Certificate.SharedKeys.v32831, maskMove60), (EN.Certificate.SharedKeys.v32753, maskMove79), (EN.Certificate.SharedKeys.v32831, maskMove62), (EN.Certificate.SharedKeys.v33000, maskMove80), (EN.Certificate.SharedKeys.v33069, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-20377) 16777216, #[(⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06109, maskMove81), (EN.Certificate.SharedKeys.v18394, maskMove82), (EN.Certificate.SharedKeys.v18650, maskMove35), (EN.Certificate.SharedKeys.v19411, maskMove66), (EN.Certificate.SharedKeys.v19569, maskMove36), (EN.Certificate.SharedKeys.v22685, maskMove83), (EN.Certificate.SharedKeys.v22931, maskMove39), (EN.Certificate.SharedKeys.v23223, maskMove68), (EN.Certificate.SharedKeys.v23297, maskMove40), (EN.Certificate.SharedKeys.v25747, maskMove84), (EN.Certificate.SharedKeys.v25884, maskMove43), (EN.Certificate.SharedKeys.v26552, maskMove70), (EN.Certificate.SharedKeys.v26794, maskMove44), (EN.Certificate.SharedKeys.v30425, maskMove85), (EN.Certificate.SharedKeys.v30465, maskMove47), (EN.Certificate.SharedKeys.v30900, maskMove72), (EN.Certificate.SharedKeys.v30949, maskMove48), (EN.Certificate.SharedKeys.v27440, maskMove86), (EN.Certificate.SharedKeys.v28303, maskMove51), (EN.Certificate.SharedKeys.v27600, maskMove74), (EN.Certificate.SharedKeys.v28423, maskMove52), (EN.Certificate.SharedKeys.v31325, maskMove87), (EN.Certificate.SharedKeys.v31358, maskMove55), (EN.Certificate.SharedKeys.v31667, maskMove76), (EN.Certificate.SharedKeys.v31708, maskMove56), (EN.Certificate.SharedKeys.v32621, maskMove88), (EN.Certificate.SharedKeys.v32687, maskMove59), (EN.Certificate.SharedKeys.v32753, maskMove78), (EN.Certificate.SharedKeys.v32831, maskMove60), (EN.Certificate.SharedKeys.v32884, maskMove89), (EN.Certificate.SharedKeys.v32942, maskMove63), (EN.Certificate.SharedKeys.v33000, maskMove80), (EN.Certificate.SharedKeys.v33069, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-20377) 16777216, #[(⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1056283) 67108864, #[(⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06108, maskMove32), (EN.Certificate.SharedKeys.v21766, maskMove90), (EN.Certificate.SharedKeys.v22108, maskMove41), (EN.Certificate.SharedKeys.v24183, maskMove69), (EN.Certificate.SharedKeys.v24300, maskMove42), (EN.Certificate.SharedKeys.v25747, maskMove84), (EN.Certificate.SharedKeys.v25884, maskMove43), (EN.Certificate.SharedKeys.v26552, maskMove70), (EN.Certificate.SharedKeys.v26794, maskMove44), (EN.Certificate.SharedKeys.v25747, maskMove91), (EN.Certificate.SharedKeys.v25884, maskMove45), (EN.Certificate.SharedKeys.v26552, maskMove71), (EN.Certificate.SharedKeys.v26794, maskMove46), (EN.Certificate.SharedKeys.v30425, maskMove85), (EN.Certificate.SharedKeys.v30465, maskMove47), (EN.Certificate.SharedKeys.v30900, maskMove72), (EN.Certificate.SharedKeys.v30949, maskMove48), (EN.Certificate.SharedKeys.v32065, maskMove92), (EN.Certificate.SharedKeys.v32099, maskMove57), (EN.Certificate.SharedKeys.v32533, maskMove77), (EN.Certificate.SharedKeys.v32568, maskMove58), (EN.Certificate.SharedKeys.v32621, maskMove88), (EN.Certificate.SharedKeys.v32687, maskMove59), (EN.Certificate.SharedKeys.v32753, maskMove78), (EN.Certificate.SharedKeys.v32831, maskMove60), (EN.Certificate.SharedKeys.v32621, maskMove93), (EN.Certificate.SharedKeys.v32687, maskMove61), (EN.Certificate.SharedKeys.v32753, maskMove79), (EN.Certificate.SharedKeys.v32831, maskMove62), (EN.Certificate.SharedKeys.v32884, maskMove89), (EN.Certificate.SharedKeys.v32942, maskMove63), (EN.Certificate.SharedKeys.v33000, maskMove80), (EN.Certificate.SharedKeys.v33069, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-383569) 67108864, #[(⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06107, maskMove32), (EN.Certificate.SharedKeys.v24172, maskMove94), (EN.Certificate.SharedKeys.v25149, maskMove49), (EN.Certificate.SharedKeys.v24593, maskMove73), (EN.Certificate.SharedKeys.v25232, maskMove50), (EN.Certificate.SharedKeys.v27440, maskMove86), (EN.Certificate.SharedKeys.v28303, maskMove51), (EN.Certificate.SharedKeys.v27600, maskMove74), (EN.Certificate.SharedKeys.v28423, maskMove52), (EN.Certificate.SharedKeys.v27440, maskMove95), (EN.Certificate.SharedKeys.v28303, maskMove53), (EN.Certificate.SharedKeys.v27600, maskMove75), (EN.Certificate.SharedKeys.v28423, maskMove54), (EN.Certificate.SharedKeys.v31325, maskMove87), (EN.Certificate.SharedKeys.v31358, maskMove55), (EN.Certificate.SharedKeys.v31667, maskMove76), (EN.Certificate.SharedKeys.v31708, maskMove56), (EN.Certificate.SharedKeys.v32065, maskMove92), (EN.Certificate.SharedKeys.v32099, maskMove57), (EN.Certificate.SharedKeys.v32533, maskMove77), (EN.Certificate.SharedKeys.v32568, maskMove58), (EN.Certificate.SharedKeys.v32621, maskMove88), (EN.Certificate.SharedKeys.v32687, maskMove59), (EN.Certificate.SharedKeys.v32753, maskMove78), (EN.Certificate.SharedKeys.v32831, maskMove60), (EN.Certificate.SharedKeys.v32621, maskMove93), (EN.Certificate.SharedKeys.v32687, maskMove61), (EN.Certificate.SharedKeys.v32753, maskMove79), (EN.Certificate.SharedKeys.v32831, maskMove62), (EN.Certificate.SharedKeys.v32884, maskMove89), (EN.Certificate.SharedKeys.v32942, maskMove63), (EN.Certificate.SharedKeys.v33000, maskMove80), (EN.Certificate.SharedKeys.v33069, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-238621) 67108864, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06117, maskMove32), (EN.Certificate.SharedKeys.v16534, maskMove33), (EN.Certificate.SharedKeys.v17304, maskMove34), (EN.Certificate.SharedKeys.v18651, maskMove35), (EN.Certificate.SharedKeys.v19570, maskMove36), (EN.Certificate.SharedKeys.v18651, maskMove37), (EN.Certificate.SharedKeys.v19570, maskMove38), (EN.Certificate.SharedKeys.v22932, maskMove39), (EN.Certificate.SharedKeys.v23298, maskMove40), (EN.Certificate.SharedKeys.v22111, maskMove41), (EN.Certificate.SharedKeys.v24302, maskMove42), (EN.Certificate.SharedKeys.v25885, maskMove43), (EN.Certificate.SharedKeys.v26795, maskMove44), (EN.Certificate.SharedKeys.v25885, maskMove45), (EN.Certificate.SharedKeys.v26795, maskMove46), (EN.Certificate.SharedKeys.v30466, maskMove47), (EN.Certificate.SharedKeys.v30950, maskMove48), (EN.Certificate.SharedKeys.v25144, maskMove49), (EN.Certificate.SharedKeys.v25229, maskMove50), (EN.Certificate.SharedKeys.v28297, maskMove51), (EN.Certificate.SharedKeys.v28419, maskMove52), (EN.Certificate.SharedKeys.v28297, maskMove53), (EN.Certificate.SharedKeys.v28419, maskMove54), (EN.Certificate.SharedKeys.v31359, maskMove96), (EN.Certificate.SharedKeys.v31709, maskMove97), (EN.Certificate.SharedKeys.v32100, maskMove57), (EN.Certificate.SharedKeys.v32569, maskMove58), (EN.Certificate.SharedKeys.v32688, maskMove59), (EN.Certificate.SharedKeys.v32832, maskMove60), (EN.Certificate.SharedKeys.v32688, maskMove61), (EN.Certificate.SharedKeys.v32832, maskMove62), (EN.Certificate.SharedKeys.v32943, maskMove63), (EN.Certificate.SharedKeys.v33070, maskMove64)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-548855) 67108864, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06116, maskMove32), (EN.Certificate.SharedKeys.v16768, maskMove65), (EN.Certificate.SharedKeys.v17304, maskMove34), (EN.Certificate.SharedKeys.v19412, maskMove66), (EN.Certificate.SharedKeys.v19570, maskMove36), (EN.Certificate.SharedKeys.v19412, maskMove67), (EN.Certificate.SharedKeys.v19570, maskMove38), (EN.Certificate.SharedKeys.v23224, maskMove68), (EN.Certificate.SharedKeys.v23298, maskMove40), (EN.Certificate.SharedKeys.v24184, maskMove69), (EN.Certificate.SharedKeys.v24302, maskMove42), (EN.Certificate.SharedKeys.v26553, maskMove70), (EN.Certificate.SharedKeys.v26795, maskMove44), (EN.Certificate.SharedKeys.v26553, maskMove71), (EN.Certificate.SharedKeys.v26795, maskMove46), (EN.Certificate.SharedKeys.v30901, maskMove72), (EN.Certificate.SharedKeys.v30950, maskMove48), (EN.Certificate.SharedKeys.v24590, maskMove73), (EN.Certificate.SharedKeys.v25229, maskMove50), (EN.Certificate.SharedKeys.v27596, maskMove74), (EN.Certificate.SharedKeys.v28419, maskMove52), (EN.Certificate.SharedKeys.v27596, maskMove75), (EN.Certificate.SharedKeys.v28419, maskMove54), (EN.Certificate.SharedKeys.v31660, maskMove76), (EN.Certificate.SharedKeys.v31709, maskMove97), (EN.Certificate.SharedKeys.v32534, maskMove77), (EN.Certificate.SharedKeys.v32569, maskMove58), (EN.Certificate.SharedKeys.v32754, maskMove78), (EN.Certificate.SharedKeys.v32832, maskMove60), (EN.Certificate.SharedKeys.v32754, maskMove79), (EN.Certificate.SharedKeys.v32832, maskMove62), (EN.Certificate.SharedKeys.v33001, maskMove80), (EN.Certificate.SharedKeys.v33070, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-60983) 16777216, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06115, maskMove81), (EN.Certificate.SharedKeys.v18395, maskMove82), (EN.Certificate.SharedKeys.v18651, maskMove35), (EN.Certificate.SharedKeys.v19412, maskMove66), (EN.Certificate.SharedKeys.v19570, maskMove36), (EN.Certificate.SharedKeys.v22686, maskMove83), (EN.Certificate.SharedKeys.v22932, maskMove39), (EN.Certificate.SharedKeys.v23224, maskMove68), (EN.Certificate.SharedKeys.v23298, maskMove40), (EN.Certificate.SharedKeys.v25748, maskMove84), (EN.Certificate.SharedKeys.v25885, maskMove43), (EN.Certificate.SharedKeys.v26553, maskMove70), (EN.Certificate.SharedKeys.v26795, maskMove44), (EN.Certificate.SharedKeys.v30426, maskMove85), (EN.Certificate.SharedKeys.v30466, maskMove47), (EN.Certificate.SharedKeys.v30901, maskMove72), (EN.Certificate.SharedKeys.v30950, maskMove48), (EN.Certificate.SharedKeys.v27436, maskMove86), (EN.Certificate.SharedKeys.v28297, maskMove51), (EN.Certificate.SharedKeys.v27596, maskMove74), (EN.Certificate.SharedKeys.v28419, maskMove52), (EN.Certificate.SharedKeys.v31319, maskMove87), (EN.Certificate.SharedKeys.v31359, maskMove96), (EN.Certificate.SharedKeys.v31660, maskMove76), (EN.Certificate.SharedKeys.v31709, maskMove97), (EN.Certificate.SharedKeys.v32622, maskMove88), (EN.Certificate.SharedKeys.v32688, maskMove59), (EN.Certificate.SharedKeys.v32754, maskMove78), (EN.Certificate.SharedKeys.v32832, maskMove60), (EN.Certificate.SharedKeys.v32885, maskMove89), (EN.Certificate.SharedKeys.v32943, maskMove63), (EN.Certificate.SharedKeys.v33001, maskMove80), (EN.Certificate.SharedKeys.v33070, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-60983) 16777216, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (75237) 67108864, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06114, maskMove32), (EN.Certificate.SharedKeys.v21768, maskMove90), (EN.Certificate.SharedKeys.v22111, maskMove41), (EN.Certificate.SharedKeys.v24184, maskMove69), (EN.Certificate.SharedKeys.v24302, maskMove42), (EN.Certificate.SharedKeys.v25748, maskMove84), (EN.Certificate.SharedKeys.v25885, maskMove43), (EN.Certificate.SharedKeys.v26553, maskMove70), (EN.Certificate.SharedKeys.v26795, maskMove44), (EN.Certificate.SharedKeys.v25748, maskMove91), (EN.Certificate.SharedKeys.v25885, maskMove45), (EN.Certificate.SharedKeys.v26553, maskMove71), (EN.Certificate.SharedKeys.v26795, maskMove46), (EN.Certificate.SharedKeys.v30426, maskMove85), (EN.Certificate.SharedKeys.v30466, maskMove47), (EN.Certificate.SharedKeys.v30901, maskMove72), (EN.Certificate.SharedKeys.v30950, maskMove48), (EN.Certificate.SharedKeys.v32066, maskMove98), (EN.Certificate.SharedKeys.v32100, maskMove57), (EN.Certificate.SharedKeys.v32534, maskMove77), (EN.Certificate.SharedKeys.v32569, maskMove58), (EN.Certificate.SharedKeys.v32622, maskMove88), (EN.Certificate.SharedKeys.v32688, maskMove59), (EN.Certificate.SharedKeys.v32754, maskMove78), (EN.Certificate.SharedKeys.v32832, maskMove60), (EN.Certificate.SharedKeys.v32622, maskMove93), (EN.Certificate.SharedKeys.v32688, maskMove61), (EN.Certificate.SharedKeys.v32754, maskMove79), (EN.Certificate.SharedKeys.v32832, maskMove62), (EN.Certificate.SharedKeys.v32885, maskMove89), (EN.Certificate.SharedKeys.v32943, maskMove63), (EN.Certificate.SharedKeys.v33001, maskMove80), (EN.Certificate.SharedKeys.v33070, maskMove64)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06896
end
