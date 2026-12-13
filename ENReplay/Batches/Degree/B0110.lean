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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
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
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07040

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
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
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
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove152 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove153 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove154 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove155 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove156 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove157 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove158 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove159 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove160 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove161 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove162 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove163 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove164 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove165 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove167 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove168 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove169 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove170 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove171 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove172 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove173 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5275135) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02499, maskMove0), (EN.Certificate.SharedKeys.v06203, maskMove1), (EN.Certificate.SharedKeys.v07403, maskMove2), (EN.Certificate.SharedKeys.v09734, maskMove3), (EN.Certificate.SharedKeys.v10206, maskMove4), (EN.Certificate.SharedKeys.v12410, maskMove5), (EN.Certificate.SharedKeys.v12499, maskMove6), (EN.Certificate.SharedKeys.v12987, maskMove7), (EN.Certificate.SharedKeys.v13346, maskMove8), (EN.Certificate.SharedKeys.v09734, maskMove9), (EN.Certificate.SharedKeys.v10206, maskMove10), (EN.Certificate.SharedKeys.v13025, maskMove11), (EN.Certificate.SharedKeys.v13384, maskMove12), (EN.Certificate.SharedKeys.v12987, maskMove13), (EN.Certificate.SharedKeys.v13346, maskMove14), (EN.Certificate.SharedKeys.v14534, maskMove15), (EN.Certificate.SharedKeys.v14595, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1395875) 67108864, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06206, maskMove17), (EN.Certificate.SharedKeys.v16549, maskMove18), (EN.Certificate.SharedKeys.v17320, maskMove19), (EN.Certificate.SharedKeys.v18675, maskMove20), (EN.Certificate.SharedKeys.v19604, maskMove21), (EN.Certificate.SharedKeys.v18675, maskMove22), (EN.Certificate.SharedKeys.v19604, maskMove23), (EN.Certificate.SharedKeys.v22951, maskMove24), (EN.Certificate.SharedKeys.v23327, maskMove25), (EN.Certificate.SharedKeys.v22144, maskMove26), (EN.Certificate.SharedKeys.v24322, maskMove27), (EN.Certificate.SharedKeys.v25917, maskMove28), (EN.Certificate.SharedKeys.v26836, maskMove29), (EN.Certificate.SharedKeys.v25917, maskMove30), (EN.Certificate.SharedKeys.v26836, maskMove31), (EN.Certificate.SharedKeys.v30484, maskMove32), (EN.Certificate.SharedKeys.v30974, maskMove33), (EN.Certificate.SharedKeys.v25153, maskMove34), (EN.Certificate.SharedKeys.v25235, maskMove35), (EN.Certificate.SharedKeys.v28310, maskMove36), (EN.Certificate.SharedKeys.v28430, maskMove37), (EN.Certificate.SharedKeys.v28310, maskMove38), (EN.Certificate.SharedKeys.v28430, maskMove39), (EN.Certificate.SharedKeys.v31375, maskMove40), (EN.Certificate.SharedKeys.v31730, maskMove41), (EN.Certificate.SharedKeys.v32127, maskMove42), (EN.Certificate.SharedKeys.v32586, maskMove43), (EN.Certificate.SharedKeys.v32707, maskMove44), (EN.Certificate.SharedKeys.v32851, maskMove45), (EN.Certificate.SharedKeys.v32707, maskMove46), (EN.Certificate.SharedKeys.v32851, maskMove47), (EN.Certificate.SharedKeys.v32957, maskMove48), (EN.Certificate.SharedKeys.v33084, maskMove49)]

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
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-18839) 67108864, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06205, maskMove17), (EN.Certificate.SharedKeys.v16772, maskMove50), (EN.Certificate.SharedKeys.v17320, maskMove19), (EN.Certificate.SharedKeys.v19433, maskMove51), (EN.Certificate.SharedKeys.v19604, maskMove21), (EN.Certificate.SharedKeys.v19433, maskMove52), (EN.Certificate.SharedKeys.v19604, maskMove23), (EN.Certificate.SharedKeys.v23239, maskMove53), (EN.Certificate.SharedKeys.v23327, maskMove25), (EN.Certificate.SharedKeys.v24211, maskMove54), (EN.Certificate.SharedKeys.v24322, maskMove27), (EN.Certificate.SharedKeys.v26594, maskMove55), (EN.Certificate.SharedKeys.v26836, maskMove29), (EN.Certificate.SharedKeys.v26594, maskMove56), (EN.Certificate.SharedKeys.v26836, maskMove31), (EN.Certificate.SharedKeys.v30938, maskMove57), (EN.Certificate.SharedKeys.v30974, maskMove33), (EN.Certificate.SharedKeys.v24598, maskMove58), (EN.Certificate.SharedKeys.v25235, maskMove35), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v28430, maskMove37), (EN.Certificate.SharedKeys.v27607, maskMove60), (EN.Certificate.SharedKeys.v28430, maskMove39), (EN.Certificate.SharedKeys.v31697, maskMove61), (EN.Certificate.SharedKeys.v31730, maskMove41), (EN.Certificate.SharedKeys.v32551, maskMove62), (EN.Certificate.SharedKeys.v32586, maskMove43), (EN.Certificate.SharedKeys.v32773, maskMove63), (EN.Certificate.SharedKeys.v32851, maskMove45), (EN.Certificate.SharedKeys.v32773, maskMove64), (EN.Certificate.SharedKeys.v32851, maskMove47), (EN.Certificate.SharedKeys.v33015, maskMove65), (EN.Certificate.SharedKeys.v33084, maskMove49)]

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
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-84749) 33554432, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06204, maskMove66), (EN.Certificate.SharedKeys.v18394, maskMove67), (EN.Certificate.SharedKeys.v18675, maskMove20), (EN.Certificate.SharedKeys.v19433, maskMove51), (EN.Certificate.SharedKeys.v19604, maskMove21), (EN.Certificate.SharedKeys.v22705, maskMove68), (EN.Certificate.SharedKeys.v22951, maskMove24), (EN.Certificate.SharedKeys.v23239, maskMove53), (EN.Certificate.SharedKeys.v23327, maskMove25), (EN.Certificate.SharedKeys.v25773, maskMove69), (EN.Certificate.SharedKeys.v25917, maskMove28), (EN.Certificate.SharedKeys.v26594, maskMove55), (EN.Certificate.SharedKeys.v26836, maskMove29), (EN.Certificate.SharedKeys.v30455, maskMove70), (EN.Certificate.SharedKeys.v30484, maskMove32), (EN.Certificate.SharedKeys.v30938, maskMove57), (EN.Certificate.SharedKeys.v30974, maskMove33), (EN.Certificate.SharedKeys.v27440, maskMove71), (EN.Certificate.SharedKeys.v28310, maskMove36), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v28430, maskMove37), (EN.Certificate.SharedKeys.v31348, maskMove72), (EN.Certificate.SharedKeys.v31375, maskMove40), (EN.Certificate.SharedKeys.v31697, maskMove61), (EN.Certificate.SharedKeys.v31730, maskMove41), (EN.Certificate.SharedKeys.v32641, maskMove73), (EN.Certificate.SharedKeys.v32707, maskMove44), (EN.Certificate.SharedKeys.v32773, maskMove63), (EN.Certificate.SharedKeys.v32851, maskMove45), (EN.Certificate.SharedKeys.v32899, maskMove74), (EN.Certificate.SharedKeys.v32957, maskMove48), (EN.Certificate.SharedKeys.v33015, maskMove65), (EN.Certificate.SharedKeys.v33084, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-84749) 33554432, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1244363) 67108864, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06203, maskMove17), (EN.Certificate.SharedKeys.v21784, maskMove75), (EN.Certificate.SharedKeys.v22144, maskMove26), (EN.Certificate.SharedKeys.v24211, maskMove54), (EN.Certificate.SharedKeys.v24322, maskMove27), (EN.Certificate.SharedKeys.v25773, maskMove69), (EN.Certificate.SharedKeys.v25917, maskMove28), (EN.Certificate.SharedKeys.v26594, maskMove55), (EN.Certificate.SharedKeys.v26836, maskMove29), (EN.Certificate.SharedKeys.v25773, maskMove76), (EN.Certificate.SharedKeys.v25917, maskMove30), (EN.Certificate.SharedKeys.v26594, maskMove56), (EN.Certificate.SharedKeys.v26836, maskMove31), (EN.Certificate.SharedKeys.v30455, maskMove70), (EN.Certificate.SharedKeys.v30484, maskMove32), (EN.Certificate.SharedKeys.v30938, maskMove57), (EN.Certificate.SharedKeys.v30974, maskMove33), (EN.Certificate.SharedKeys.v32081, maskMove77), (EN.Certificate.SharedKeys.v32127, maskMove42), (EN.Certificate.SharedKeys.v32551, maskMove62), (EN.Certificate.SharedKeys.v32586, maskMove43), (EN.Certificate.SharedKeys.v32641, maskMove73), (EN.Certificate.SharedKeys.v32707, maskMove44), (EN.Certificate.SharedKeys.v32773, maskMove63), (EN.Certificate.SharedKeys.v32851, maskMove45), (EN.Certificate.SharedKeys.v32641, maskMove78), (EN.Certificate.SharedKeys.v32707, maskMove46), (EN.Certificate.SharedKeys.v32773, maskMove64), (EN.Certificate.SharedKeys.v32851, maskMove47), (EN.Certificate.SharedKeys.v32899, maskMove74), (EN.Certificate.SharedKeys.v32957, maskMove48), (EN.Certificate.SharedKeys.v33015, maskMove65), (EN.Certificate.SharedKeys.v33084, maskMove49)]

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
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-8199) 4194304, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06202, maskMove17), (EN.Certificate.SharedKeys.v24174, maskMove79), (EN.Certificate.SharedKeys.v25153, maskMove34), (EN.Certificate.SharedKeys.v24598, maskMove58), (EN.Certificate.SharedKeys.v25235, maskMove35), (EN.Certificate.SharedKeys.v27440, maskMove71), (EN.Certificate.SharedKeys.v28310, maskMove36), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v28430, maskMove37), (EN.Certificate.SharedKeys.v27440, maskMove80), (EN.Certificate.SharedKeys.v28310, maskMove38), (EN.Certificate.SharedKeys.v27607, maskMove60), (EN.Certificate.SharedKeys.v28430, maskMove39), (EN.Certificate.SharedKeys.v31348, maskMove72), (EN.Certificate.SharedKeys.v31375, maskMove40), (EN.Certificate.SharedKeys.v31697, maskMove61), (EN.Certificate.SharedKeys.v31730, maskMove41), (EN.Certificate.SharedKeys.v32081, maskMove77), (EN.Certificate.SharedKeys.v32127, maskMove42), (EN.Certificate.SharedKeys.v32551, maskMove62), (EN.Certificate.SharedKeys.v32586, maskMove43), (EN.Certificate.SharedKeys.v32641, maskMove73), (EN.Certificate.SharedKeys.v32707, maskMove44), (EN.Certificate.SharedKeys.v32773, maskMove63), (EN.Certificate.SharedKeys.v32851, maskMove45), (EN.Certificate.SharedKeys.v32641, maskMove78), (EN.Certificate.SharedKeys.v32707, maskMove46), (EN.Certificate.SharedKeys.v32773, maskMove64), (EN.Certificate.SharedKeys.v32851, maskMove47), (EN.Certificate.SharedKeys.v32899, maskMove74), (EN.Certificate.SharedKeys.v32957, maskMove48), (EN.Certificate.SharedKeys.v33015, maskMove65), (EN.Certificate.SharedKeys.v33084, maskMove49)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (429091) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02625, maskMove81), (EN.Certificate.SharedKeys.v06213, maskMove82), (EN.Certificate.SharedKeys.v09617, maskMove83), (EN.Certificate.SharedKeys.v07826, maskMove84), (EN.Certificate.SharedKeys.v10625, maskMove85), (EN.Certificate.SharedKeys.v12547, maskMove86), (EN.Certificate.SharedKeys.v12877, maskMove87), (EN.Certificate.SharedKeys.v12963, maskMove88), (EN.Certificate.SharedKeys.v13724, maskMove89), (EN.Certificate.SharedKeys.v10280, maskMove90), (EN.Certificate.SharedKeys.v13464, maskMove91), (EN.Certificate.SharedKeys.v11201, maskMove92), (EN.Certificate.SharedKeys.v13970, maskMove93), (EN.Certificate.SharedKeys.v14679, maskMove94), (EN.Certificate.SharedKeys.v14827, maskMove95), (EN.Certificate.SharedKeys.v14860, maskMove96), (EN.Certificate.SharedKeys.v15071, maskMove97)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2287273) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02632, maskMove81), (EN.Certificate.SharedKeys.v05648, maskMove98), (EN.Certificate.SharedKeys.v07650, maskMove99), (EN.Certificate.SharedKeys.v09709, maskMove100), (EN.Certificate.SharedKeys.v10532, maskMove101), (EN.Certificate.SharedKeys.v07826, maskMove84), (EN.Certificate.SharedKeys.v10625, maskMove85), (EN.Certificate.SharedKeys.v12963, maskMove88), (EN.Certificate.SharedKeys.v13724, maskMove89), (EN.Certificate.SharedKeys.v10034, maskMove102), (EN.Certificate.SharedKeys.v13106, maskMove103), (EN.Certificate.SharedKeys.v13567, maskMove104), (EN.Certificate.SharedKeys.v13934, maskMove105), (EN.Certificate.SharedKeys.v11201, maskMove92), (EN.Certificate.SharedKeys.v13970, maskMove93), (EN.Certificate.SharedKeys.v14860, maskMove96), (EN.Certificate.SharedKeys.v15071, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2559) 65536, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02637, maskMove81), (EN.Certificate.SharedKeys.v05542, maskMove106), (EN.Certificate.SharedKeys.v07650, maskMove99), (EN.Certificate.SharedKeys.v07783, maskMove107), (EN.Certificate.SharedKeys.v10532, maskMove101), (EN.Certificate.SharedKeys.v09617, maskMove83), (EN.Certificate.SharedKeys.v10625, maskMove85), (EN.Certificate.SharedKeys.v12877, maskMove87), (EN.Certificate.SharedKeys.v13724, maskMove89), (EN.Certificate.SharedKeys.v09906, maskMove108), (EN.Certificate.SharedKeys.v13106, maskMove103), (EN.Certificate.SharedKeys.v11171, maskMove109), (EN.Certificate.SharedKeys.v13934, maskMove105), (EN.Certificate.SharedKeys.v13464, maskMove91), (EN.Certificate.SharedKeys.v13970, maskMove93), (EN.Certificate.SharedKeys.v14827, maskMove95), (EN.Certificate.SharedKeys.v15071, maskMove97)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-164213) 8388608, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02624, maskMove81), (EN.Certificate.SharedKeys.v08315, maskMove110), (EN.Certificate.SharedKeys.v09906, maskMove108), (EN.Certificate.SharedKeys.v10034, maskMove102), (EN.Certificate.SharedKeys.v13106, maskMove103), (EN.Certificate.SharedKeys.v10400, maskMove111), (EN.Certificate.SharedKeys.v11171, maskMove109), (EN.Certificate.SharedKeys.v13567, maskMove104), (EN.Certificate.SharedKeys.v13934, maskMove105), (EN.Certificate.SharedKeys.v10280, maskMove90), (EN.Certificate.SharedKeys.v13464, maskMove91), (EN.Certificate.SharedKeys.v11201, maskMove92), (EN.Certificate.SharedKeys.v13970, maskMove93), (EN.Certificate.SharedKeys.v14679, maskMove94), (EN.Certificate.SharedKeys.v14827, maskMove95), (EN.Certificate.SharedKeys.v14860, maskMove96), (EN.Certificate.SharedKeys.v15071, maskMove97)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1888193) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02628, maskMove81), (EN.Certificate.SharedKeys.v06384, maskMove112), (EN.Certificate.SharedKeys.v07783, maskMove107), (EN.Certificate.SharedKeys.v09709, maskMove100), (EN.Certificate.SharedKeys.v10532, maskMove101), (EN.Certificate.SharedKeys.v12547, maskMove86), (EN.Certificate.SharedKeys.v12877, maskMove87), (EN.Certificate.SharedKeys.v12963, maskMove88), (EN.Certificate.SharedKeys.v13724, maskMove89), (EN.Certificate.SharedKeys.v10400, maskMove111), (EN.Certificate.SharedKeys.v11171, maskMove109), (EN.Certificate.SharedKeys.v13567, maskMove104), (EN.Certificate.SharedKeys.v13934, maskMove105), (EN.Certificate.SharedKeys.v14679, maskMove94), (EN.Certificate.SharedKeys.v14827, maskMove95), (EN.Certificate.SharedKeys.v14860, maskMove96), (EN.Certificate.SharedKeys.v15071, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-927453) 67108864, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06213, maskMove113), (EN.Certificate.SharedKeys.v16550, maskMove114), (EN.Certificate.SharedKeys.v17321, maskMove115), (EN.Certificate.SharedKeys.v18633, maskMove116), (EN.Certificate.SharedKeys.v19605, maskMove117), (EN.Certificate.SharedKeys.v18709, maskMove118), (EN.Certificate.SharedKeys.v19726, maskMove119), (EN.Certificate.SharedKeys.v22955, maskMove120), (EN.Certificate.SharedKeys.v23328, maskMove121), (EN.Certificate.SharedKeys.v22190, maskMove122), (EN.Certificate.SharedKeys.v24325, maskMove123), (EN.Certificate.SharedKeys.v25865, maskMove124), (EN.Certificate.SharedKeys.v26839, maskMove125), (EN.Certificate.SharedKeys.v26292, maskMove126), (EN.Certificate.SharedKeys.v27063, maskMove127), (EN.Certificate.SharedKeys.v30530, maskMove128), (EN.Certificate.SharedKeys.v31029, maskMove129), (EN.Certificate.SharedKeys.v25164, maskMove130), (EN.Certificate.SharedKeys.v25372, maskMove131), (EN.Certificate.SharedKeys.v28322, maskMove132), (EN.Certificate.SharedKeys.v29014, maskMove133), (EN.Certificate.SharedKeys.v28543, maskMove134), (EN.Certificate.SharedKeys.v29214, maskMove135), (EN.Certificate.SharedKeys.v31418, maskMove136), (EN.Certificate.SharedKeys.v31781, maskMove137), (EN.Certificate.SharedKeys.v32165, maskMove138), (EN.Certificate.SharedKeys.v32653, maskMove139), (EN.Certificate.SharedKeys.v33127, maskMove140), (EN.Certificate.SharedKeys.v33277, maskMove141), (EN.Certificate.SharedKeys.v33343, maskMove142), (EN.Certificate.SharedKeys.v33490, maskMove143), (EN.Certificate.SharedKeys.v33634, maskMove144), (EN.Certificate.SharedKeys.v33803, maskMove145)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1472323) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06212, maskMove113), (EN.Certificate.SharedKeys.v16959, maskMove146), (EN.Certificate.SharedKeys.v17321, maskMove115), (EN.Certificate.SharedKeys.v19435, maskMove147), (EN.Certificate.SharedKeys.v19605, maskMove117), (EN.Certificate.SharedKeys.v19505, maskMove148), (EN.Certificate.SharedKeys.v19726, maskMove119), (EN.Certificate.SharedKeys.v23241, maskMove149), (EN.Certificate.SharedKeys.v23328, maskMove121), (EN.Certificate.SharedKeys.v24212, maskMove150), (EN.Certificate.SharedKeys.v24325, maskMove123), (EN.Certificate.SharedKeys.v26597, maskMove151), (EN.Certificate.SharedKeys.v26839, maskMove125), (EN.Certificate.SharedKeys.v26983, maskMove152), (EN.Certificate.SharedKeys.v27063, maskMove127), (EN.Certificate.SharedKeys.v30975, maskMove153), (EN.Certificate.SharedKeys.v31029, maskMove129), (EN.Certificate.SharedKeys.v24916, maskMove154), (EN.Certificate.SharedKeys.v25372, maskMove131), (EN.Certificate.SharedKeys.v27847, maskMove155), (EN.Certificate.SharedKeys.v29014, maskMove133), (EN.Certificate.SharedKeys.v29082, maskMove156), (EN.Certificate.SharedKeys.v29214, maskMove135), (EN.Certificate.SharedKeys.v31731, maskMove157), (EN.Certificate.SharedKeys.v31781, maskMove137), (EN.Certificate.SharedKeys.v32587, maskMove158), (EN.Certificate.SharedKeys.v32653, maskMove139), (EN.Certificate.SharedKeys.v33199, maskMove159), (EN.Certificate.SharedKeys.v33277, maskMove141), (EN.Certificate.SharedKeys.v33412, maskMove160), (EN.Certificate.SharedKeys.v33490, maskMove143), (EN.Certificate.SharedKeys.v33712, maskMove161), (EN.Certificate.SharedKeys.v33803, maskMove145)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1694405) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06211, maskMove113), (EN.Certificate.SharedKeys.v18019, maskMove162), (EN.Certificate.SharedKeys.v18633, maskMove116), (EN.Certificate.SharedKeys.v19435, maskMove147), (EN.Certificate.SharedKeys.v19605, maskMove117), (EN.Certificate.SharedKeys.v22709, maskMove163), (EN.Certificate.SharedKeys.v22955, maskMove120), (EN.Certificate.SharedKeys.v23241, maskMove149), (EN.Certificate.SharedKeys.v23328, maskMove121), (EN.Certificate.SharedKeys.v24756, maskMove164), (EN.Certificate.SharedKeys.v25865, maskMove124), (EN.Certificate.SharedKeys.v26597, maskMove151), (EN.Certificate.SharedKeys.v26839, maskMove125), (EN.Certificate.SharedKeys.v30485, maskMove165), (EN.Certificate.SharedKeys.v30530, maskMove128), (EN.Certificate.SharedKeys.v30975, maskMove153), (EN.Certificate.SharedKeys.v31029, maskMove129), (EN.Certificate.SharedKeys.v27474, maskMove166), (EN.Certificate.SharedKeys.v28322, maskMove132), (EN.Certificate.SharedKeys.v27847, maskMove155), (EN.Certificate.SharedKeys.v29014, maskMove133), (EN.Certificate.SharedKeys.v31376, maskMove167), (EN.Certificate.SharedKeys.v31418, maskMove136), (EN.Certificate.SharedKeys.v31731, maskMove157), (EN.Certificate.SharedKeys.v31781, maskMove137), (EN.Certificate.SharedKeys.v33085, maskMove168), (EN.Certificate.SharedKeys.v33127, maskMove140), (EN.Certificate.SharedKeys.v33199, maskMove159), (EN.Certificate.SharedKeys.v33277, maskMove141), (EN.Certificate.SharedKeys.v33556, maskMove169), (EN.Certificate.SharedKeys.v33634, maskMove144), (EN.Certificate.SharedKeys.v33712, maskMove161), (EN.Certificate.SharedKeys.v33803, maskMove145)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2860781) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06210, maskMove113), (EN.Certificate.SharedKeys.v18431, maskMove170), (EN.Certificate.SharedKeys.v18709, maskMove118), (EN.Certificate.SharedKeys.v19505, maskMove148), (EN.Certificate.SharedKeys.v19726, maskMove119), (EN.Certificate.SharedKeys.v22709, maskMove163), (EN.Certificate.SharedKeys.v22955, maskMove120), (EN.Certificate.SharedKeys.v23241, maskMove149), (EN.Certificate.SharedKeys.v23328, maskMove121), (EN.Certificate.SharedKeys.v26070, maskMove171), (EN.Certificate.SharedKeys.v26292, maskMove126), (EN.Certificate.SharedKeys.v26983, maskMove152), (EN.Certificate.SharedKeys.v27063, maskMove127), (EN.Certificate.SharedKeys.v30485, maskMove165), (EN.Certificate.SharedKeys.v30530, maskMove128), (EN.Certificate.SharedKeys.v30975, maskMove153), (EN.Certificate.SharedKeys.v31029, maskMove129), (EN.Certificate.SharedKeys.v28433, maskMove172), (EN.Certificate.SharedKeys.v28543, maskMove134), (EN.Certificate.SharedKeys.v29082, maskMove156), (EN.Certificate.SharedKeys.v29214, maskMove135), (EN.Certificate.SharedKeys.v31376, maskMove167), (EN.Certificate.SharedKeys.v31418, maskMove136), (EN.Certificate.SharedKeys.v31731, maskMove157), (EN.Certificate.SharedKeys.v31781, maskMove137), (EN.Certificate.SharedKeys.v33305, maskMove173), (EN.Certificate.SharedKeys.v33343, maskMove142), (EN.Certificate.SharedKeys.v33412, maskMove160), (EN.Certificate.SharedKeys.v33490, maskMove143), (EN.Certificate.SharedKeys.v33556, maskMove169), (EN.Certificate.SharedKeys.v33634, maskMove144), (EN.Certificate.SharedKeys.v33712, maskMove161), (EN.Certificate.SharedKeys.v33803, maskMove145)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-682475) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06209, maskMove0), (EN.Certificate.SharedKeys.v21806, maskMove1), (EN.Certificate.SharedKeys.v22190, maskMove2), (EN.Certificate.SharedKeys.v24212, maskMove3), (EN.Certificate.SharedKeys.v24325, maskMove4), (EN.Certificate.SharedKeys.v24756, maskMove5), (EN.Certificate.SharedKeys.v25865, maskMove6), (EN.Certificate.SharedKeys.v26597, maskMove7), (EN.Certificate.SharedKeys.v26839, maskMove8), (EN.Certificate.SharedKeys.v26070, maskMove9), (EN.Certificate.SharedKeys.v26292, maskMove10), (EN.Certificate.SharedKeys.v26983, maskMove11), (EN.Certificate.SharedKeys.v27063, maskMove12), (EN.Certificate.SharedKeys.v30485, maskMove13), (EN.Certificate.SharedKeys.v30530, maskMove14), (EN.Certificate.SharedKeys.v30975, maskMove15), (EN.Certificate.SharedKeys.v31029, maskMove16), (EN.Certificate.SharedKeys.v32128, maskMove17), (EN.Certificate.SharedKeys.v32165, maskMove18), (EN.Certificate.SharedKeys.v32587, maskMove19), (EN.Certificate.SharedKeys.v32653, maskMove20), (EN.Certificate.SharedKeys.v33085, maskMove21), (EN.Certificate.SharedKeys.v33127, maskMove22), (EN.Certificate.SharedKeys.v33199, maskMove23), (EN.Certificate.SharedKeys.v33277, maskMove24), (EN.Certificate.SharedKeys.v33305, maskMove25), (EN.Certificate.SharedKeys.v33343, maskMove26), (EN.Certificate.SharedKeys.v33412, maskMove27), (EN.Certificate.SharedKeys.v33490, maskMove28), (EN.Certificate.SharedKeys.v33556, maskMove29), (EN.Certificate.SharedKeys.v33634, maskMove30), (EN.Certificate.SharedKeys.v33712, maskMove31), (EN.Certificate.SharedKeys.v33803, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-6100647) 67108864, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06208, maskMove0), (EN.Certificate.SharedKeys.v24701, maskMove33), (EN.Certificate.SharedKeys.v25164, maskMove34), (EN.Certificate.SharedKeys.v24916, maskMove35), (EN.Certificate.SharedKeys.v25372, maskMove36), (EN.Certificate.SharedKeys.v27474, maskMove37), (EN.Certificate.SharedKeys.v28322, maskMove38), (EN.Certificate.SharedKeys.v27847, maskMove39), (EN.Certificate.SharedKeys.v29014, maskMove40), (EN.Certificate.SharedKeys.v28433, maskMove41), (EN.Certificate.SharedKeys.v28543, maskMove42), (EN.Certificate.SharedKeys.v29082, maskMove43), (EN.Certificate.SharedKeys.v29214, maskMove44), (EN.Certificate.SharedKeys.v31376, maskMove45), (EN.Certificate.SharedKeys.v31418, maskMove46), (EN.Certificate.SharedKeys.v31731, maskMove47), (EN.Certificate.SharedKeys.v31781, maskMove48), (EN.Certificate.SharedKeys.v32128, maskMove17), (EN.Certificate.SharedKeys.v32165, maskMove18), (EN.Certificate.SharedKeys.v32587, maskMove19), (EN.Certificate.SharedKeys.v32653, maskMove20), (EN.Certificate.SharedKeys.v33085, maskMove21), (EN.Certificate.SharedKeys.v33127, maskMove22), (EN.Certificate.SharedKeys.v33199, maskMove23), (EN.Certificate.SharedKeys.v33277, maskMove24), (EN.Certificate.SharedKeys.v33305, maskMove25), (EN.Certificate.SharedKeys.v33343, maskMove26), (EN.Certificate.SharedKeys.v33412, maskMove27), (EN.Certificate.SharedKeys.v33490, maskMove28), (EN.Certificate.SharedKeys.v33556, maskMove29), (EN.Certificate.SharedKeys.v33634, maskMove30), (EN.Certificate.SharedKeys.v33712, maskMove31), (EN.Certificate.SharedKeys.v33803, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-623013) 33554432, #[(⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02701, maskMove49), (EN.Certificate.SharedKeys.v06220, maskMove50), (EN.Certificate.SharedKeys.v09643, maskMove51), (EN.Certificate.SharedKeys.v07833, maskMove52), (EN.Certificate.SharedKeys.v10653, maskMove53), (EN.Certificate.SharedKeys.v12527, maskMove54), (EN.Certificate.SharedKeys.v12911, maskMove55), (EN.Certificate.SharedKeys.v12976, maskMove56), (EN.Certificate.SharedKeys.v13764, maskMove57), (EN.Certificate.SharedKeys.v10287, maskMove58), (EN.Certificate.SharedKeys.v13478, maskMove59), (EN.Certificate.SharedKeys.v11214, maskMove60), (EN.Certificate.SharedKeys.v13983, maskMove61), (EN.Certificate.SharedKeys.v14665, maskMove62), (EN.Certificate.SharedKeys.v14845, maskMove63), (EN.Certificate.SharedKeys.v14866, maskMove64), (EN.Certificate.SharedKeys.v15097, maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-394139) 33554432, #[(⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02708, maskMove49), (EN.Certificate.SharedKeys.v05662, maskMove66), (EN.Certificate.SharedKeys.v07674, maskMove67), (EN.Certificate.SharedKeys.v09722, maskMove68), (EN.Certificate.SharedKeys.v10574, maskMove69), (EN.Certificate.SharedKeys.v07833, maskMove52), (EN.Certificate.SharedKeys.v10653, maskMove53), (EN.Certificate.SharedKeys.v12976, maskMove56), (EN.Certificate.SharedKeys.v13764, maskMove57), (EN.Certificate.SharedKeys.v10041, maskMove70), (EN.Certificate.SharedKeys.v13116, maskMove71), (EN.Certificate.SharedKeys.v13574, maskMove72), (EN.Certificate.SharedKeys.v13947, maskMove73), (EN.Certificate.SharedKeys.v11214, maskMove60), (EN.Certificate.SharedKeys.v13983, maskMove61), (EN.Certificate.SharedKeys.v14866, maskMove64), (EN.Certificate.SharedKeys.v15097, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (2143463) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02713, maskMove49), (EN.Certificate.SharedKeys.v05577, maskMove74), (EN.Certificate.SharedKeys.v07674, maskMove67), (EN.Certificate.SharedKeys.v07803, maskMove75), (EN.Certificate.SharedKeys.v10574, maskMove69), (EN.Certificate.SharedKeys.v09643, maskMove51), (EN.Certificate.SharedKeys.v10653, maskMove53), (EN.Certificate.SharedKeys.v12911, maskMove55), (EN.Certificate.SharedKeys.v13764, maskMove57), (EN.Certificate.SharedKeys.v09941, maskMove76), (EN.Certificate.SharedKeys.v13116, maskMove71), (EN.Certificate.SharedKeys.v11184, maskMove77), (EN.Certificate.SharedKeys.v13947, maskMove73), (EN.Certificate.SharedKeys.v13478, maskMove59), (EN.Certificate.SharedKeys.v13983, maskMove61), (EN.Certificate.SharedKeys.v14845, maskMove63), (EN.Certificate.SharedKeys.v15097, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1968795) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02700, maskMove49), (EN.Certificate.SharedKeys.v08327, maskMove78), (EN.Certificate.SharedKeys.v09941, maskMove76), (EN.Certificate.SharedKeys.v10041, maskMove70), (EN.Certificate.SharedKeys.v13116, maskMove71), (EN.Certificate.SharedKeys.v10349, maskMove79), (EN.Certificate.SharedKeys.v11184, maskMove77), (EN.Certificate.SharedKeys.v13574, maskMove72), (EN.Certificate.SharedKeys.v13947, maskMove73), (EN.Certificate.SharedKeys.v10287, maskMove58), (EN.Certificate.SharedKeys.v13478, maskMove59), (EN.Certificate.SharedKeys.v11214, maskMove60), (EN.Certificate.SharedKeys.v13983, maskMove61), (EN.Certificate.SharedKeys.v14665, maskMove62), (EN.Certificate.SharedKeys.v14845, maskMove63), (EN.Certificate.SharedKeys.v14866, maskMove64), (EN.Certificate.SharedKeys.v15097, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1672009) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02704, maskMove49), (EN.Certificate.SharedKeys.v06286, maskMove80), (EN.Certificate.SharedKeys.v07803, maskMove75), (EN.Certificate.SharedKeys.v09722, maskMove68), (EN.Certificate.SharedKeys.v10574, maskMove69), (EN.Certificate.SharedKeys.v12527, maskMove54), (EN.Certificate.SharedKeys.v12911, maskMove55), (EN.Certificate.SharedKeys.v12976, maskMove56), (EN.Certificate.SharedKeys.v13764, maskMove57), (EN.Certificate.SharedKeys.v10349, maskMove79), (EN.Certificate.SharedKeys.v11184, maskMove77), (EN.Certificate.SharedKeys.v13574, maskMove72), (EN.Certificate.SharedKeys.v13947, maskMove73), (EN.Certificate.SharedKeys.v14665, maskMove62), (EN.Certificate.SharedKeys.v14845, maskMove63), (EN.Certificate.SharedKeys.v14866, maskMove64), (EN.Certificate.SharedKeys.v15097, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (32557) 4194304, #[(⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06220, maskMove0), (EN.Certificate.SharedKeys.v16551, maskMove81), (EN.Certificate.SharedKeys.v17322, maskMove82), (EN.Certificate.SharedKeys.v18634, maskMove83), (EN.Certificate.SharedKeys.v19607, maskMove84), (EN.Certificate.SharedKeys.v18710, maskMove85), (EN.Certificate.SharedKeys.v19728, maskMove86), (EN.Certificate.SharedKeys.v22957, maskMove87), (EN.Certificate.SharedKeys.v23330, maskMove88), (EN.Certificate.SharedKeys.v22182, maskMove2), (EN.Certificate.SharedKeys.v24326, maskMove4), (EN.Certificate.SharedKeys.v25866, maskMove6), (EN.Certificate.SharedKeys.v26841, maskMove8), (EN.Certificate.SharedKeys.v26284, maskMove89), (EN.Certificate.SharedKeys.v27064, maskMove12), (EN.Certificate.SharedKeys.v30531, maskMove14), (EN.Certificate.SharedKeys.v31030, maskMove16), (EN.Certificate.SharedKeys.v25165, maskMove34), (EN.Certificate.SharedKeys.v25374, maskMove36), (EN.Certificate.SharedKeys.v28324, maskMove38), (EN.Certificate.SharedKeys.v29016, maskMove40), (EN.Certificate.SharedKeys.v28545, maskMove42), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v31419, maskMove46), (EN.Certificate.SharedKeys.v31782, maskMove48), (EN.Certificate.SharedKeys.v32166, maskMove18), (EN.Certificate.SharedKeys.v32654, maskMove20), (EN.Certificate.SharedKeys.v33128, maskMove22), (EN.Certificate.SharedKeys.v33278, maskMove24), (EN.Certificate.SharedKeys.v33344, maskMove26), (EN.Certificate.SharedKeys.v33491, maskMove28), (EN.Certificate.SharedKeys.v33635, maskMove30), (EN.Certificate.SharedKeys.v33804, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (986715) 33554432, #[(⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06219, maskMove0), (EN.Certificate.SharedKeys.v16960, maskMove90), (EN.Certificate.SharedKeys.v17322, maskMove82), (EN.Certificate.SharedKeys.v19436, maskMove91), (EN.Certificate.SharedKeys.v19607, maskMove84), (EN.Certificate.SharedKeys.v19506, maskMove92), (EN.Certificate.SharedKeys.v19728, maskMove86), (EN.Certificate.SharedKeys.v23242, maskMove93), (EN.Certificate.SharedKeys.v23330, maskMove88), (EN.Certificate.SharedKeys.v24213, maskMove3), (EN.Certificate.SharedKeys.v24326, maskMove4), (EN.Certificate.SharedKeys.v26598, maskMove7), (EN.Certificate.SharedKeys.v26841, maskMove8), (EN.Certificate.SharedKeys.v26984, maskMove94), (EN.Certificate.SharedKeys.v27064, maskMove12), (EN.Certificate.SharedKeys.v30976, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove16), (EN.Certificate.SharedKeys.v24918, maskMove35), (EN.Certificate.SharedKeys.v25374, maskMove36), (EN.Certificate.SharedKeys.v27849, maskMove39), (EN.Certificate.SharedKeys.v29016, maskMove40), (EN.Certificate.SharedKeys.v29084, maskMove43), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v31732, maskMove95), (EN.Certificate.SharedKeys.v31782, maskMove48), (EN.Certificate.SharedKeys.v32588, maskMove19), (EN.Certificate.SharedKeys.v32654, maskMove20), (EN.Certificate.SharedKeys.v33200, maskMove23), (EN.Certificate.SharedKeys.v33278, maskMove24), (EN.Certificate.SharedKeys.v33413, maskMove27), (EN.Certificate.SharedKeys.v33491, maskMove28), (EN.Certificate.SharedKeys.v33713, maskMove31), (EN.Certificate.SharedKeys.v33804, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2402393) 33554432, #[(⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06218, maskMove0), (EN.Certificate.SharedKeys.v18023, maskMove96), (EN.Certificate.SharedKeys.v18634, maskMove83), (EN.Certificate.SharedKeys.v19436, maskMove91), (EN.Certificate.SharedKeys.v19607, maskMove84), (EN.Certificate.SharedKeys.v22710, maskMove97), (EN.Certificate.SharedKeys.v22957, maskMove87), (EN.Certificate.SharedKeys.v23242, maskMove93), (EN.Certificate.SharedKeys.v23330, maskMove88), (EN.Certificate.SharedKeys.v24760, maskMove5), (EN.Certificate.SharedKeys.v25866, maskMove6), (EN.Certificate.SharedKeys.v26598, maskMove7), (EN.Certificate.SharedKeys.v26841, maskMove8), (EN.Certificate.SharedKeys.v30486, maskMove13), (EN.Certificate.SharedKeys.v30531, maskMove14), (EN.Certificate.SharedKeys.v30976, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove16), (EN.Certificate.SharedKeys.v27481, maskMove37), (EN.Certificate.SharedKeys.v28324, maskMove38), (EN.Certificate.SharedKeys.v27849, maskMove39), (EN.Certificate.SharedKeys.v29016, maskMove40), (EN.Certificate.SharedKeys.v31377, maskMove98), (EN.Certificate.SharedKeys.v31419, maskMove46), (EN.Certificate.SharedKeys.v31732, maskMove95), (EN.Certificate.SharedKeys.v31782, maskMove48), (EN.Certificate.SharedKeys.v33086, maskMove21), (EN.Certificate.SharedKeys.v33128, maskMove22), (EN.Certificate.SharedKeys.v33200, maskMove23), (EN.Certificate.SharedKeys.v33278, maskMove24), (EN.Certificate.SharedKeys.v33557, maskMove29), (EN.Certificate.SharedKeys.v33635, maskMove30), (EN.Certificate.SharedKeys.v33713, maskMove31), (EN.Certificate.SharedKeys.v33804, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3739659) 67108864, #[(⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06217, maskMove0), (EN.Certificate.SharedKeys.v18432, maskMove99), (EN.Certificate.SharedKeys.v18710, maskMove85), (EN.Certificate.SharedKeys.v19506, maskMove92), (EN.Certificate.SharedKeys.v19728, maskMove86), (EN.Certificate.SharedKeys.v22710, maskMove97), (EN.Certificate.SharedKeys.v22957, maskMove87), (EN.Certificate.SharedKeys.v23242, maskMove93), (EN.Certificate.SharedKeys.v23330, maskMove88), (EN.Certificate.SharedKeys.v26062, maskMove9), (EN.Certificate.SharedKeys.v26284, maskMove89), (EN.Certificate.SharedKeys.v26984, maskMove94), (EN.Certificate.SharedKeys.v27064, maskMove12), (EN.Certificate.SharedKeys.v30486, maskMove13), (EN.Certificate.SharedKeys.v30531, maskMove14), (EN.Certificate.SharedKeys.v30976, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove16), (EN.Certificate.SharedKeys.v28435, maskMove41), (EN.Certificate.SharedKeys.v28545, maskMove42), (EN.Certificate.SharedKeys.v29084, maskMove43), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v31377, maskMove98), (EN.Certificate.SharedKeys.v31419, maskMove46), (EN.Certificate.SharedKeys.v31732, maskMove95), (EN.Certificate.SharedKeys.v31782, maskMove48), (EN.Certificate.SharedKeys.v33306, maskMove25), (EN.Certificate.SharedKeys.v33344, maskMove26), (EN.Certificate.SharedKeys.v33413, maskMove27), (EN.Certificate.SharedKeys.v33491, maskMove28), (EN.Certificate.SharedKeys.v33557, maskMove29), (EN.Certificate.SharedKeys.v33635, maskMove30), (EN.Certificate.SharedKeys.v33713, maskMove31), (EN.Certificate.SharedKeys.v33804, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3946153) 33554432, #[(⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06216, maskMove0), (EN.Certificate.SharedKeys.v21802, maskMove1), (EN.Certificate.SharedKeys.v22182, maskMove2), (EN.Certificate.SharedKeys.v24213, maskMove3), (EN.Certificate.SharedKeys.v24326, maskMove4), (EN.Certificate.SharedKeys.v24760, maskMove5), (EN.Certificate.SharedKeys.v25866, maskMove6), (EN.Certificate.SharedKeys.v26598, maskMove7), (EN.Certificate.SharedKeys.v26841, maskMove8), (EN.Certificate.SharedKeys.v26062, maskMove9), (EN.Certificate.SharedKeys.v26284, maskMove89), (EN.Certificate.SharedKeys.v26984, maskMove94), (EN.Certificate.SharedKeys.v27064, maskMove12), (EN.Certificate.SharedKeys.v30486, maskMove13), (EN.Certificate.SharedKeys.v30531, maskMove14), (EN.Certificate.SharedKeys.v30976, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove16), (EN.Certificate.SharedKeys.v32129, maskMove17), (EN.Certificate.SharedKeys.v32166, maskMove18), (EN.Certificate.SharedKeys.v32588, maskMove19), (EN.Certificate.SharedKeys.v32654, maskMove20), (EN.Certificate.SharedKeys.v33086, maskMove21), (EN.Certificate.SharedKeys.v33128, maskMove22), (EN.Certificate.SharedKeys.v33200, maskMove23), (EN.Certificate.SharedKeys.v33278, maskMove24), (EN.Certificate.SharedKeys.v33306, maskMove25), (EN.Certificate.SharedKeys.v33344, maskMove26), (EN.Certificate.SharedKeys.v33413, maskMove27), (EN.Certificate.SharedKeys.v33491, maskMove28), (EN.Certificate.SharedKeys.v33557, maskMove29), (EN.Certificate.SharedKeys.v33635, maskMove30), (EN.Certificate.SharedKeys.v33713, maskMove31), (EN.Certificate.SharedKeys.v33804, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1132701) 8388608, #[(⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06215, maskMove0), (EN.Certificate.SharedKeys.v24702, maskMove33), (EN.Certificate.SharedKeys.v25165, maskMove34), (EN.Certificate.SharedKeys.v24918, maskMove35), (EN.Certificate.SharedKeys.v25374, maskMove36), (EN.Certificate.SharedKeys.v27481, maskMove37), (EN.Certificate.SharedKeys.v28324, maskMove38), (EN.Certificate.SharedKeys.v27849, maskMove39), (EN.Certificate.SharedKeys.v29016, maskMove40), (EN.Certificate.SharedKeys.v28435, maskMove41), (EN.Certificate.SharedKeys.v28545, maskMove42), (EN.Certificate.SharedKeys.v29084, maskMove43), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v31377, maskMove98), (EN.Certificate.SharedKeys.v31419, maskMove46), (EN.Certificate.SharedKeys.v31732, maskMove95), (EN.Certificate.SharedKeys.v31782, maskMove48), (EN.Certificate.SharedKeys.v32129, maskMove17), (EN.Certificate.SharedKeys.v32166, maskMove18), (EN.Certificate.SharedKeys.v32588, maskMove19), (EN.Certificate.SharedKeys.v32654, maskMove20), (EN.Certificate.SharedKeys.v33086, maskMove21), (EN.Certificate.SharedKeys.v33128, maskMove22), (EN.Certificate.SharedKeys.v33200, maskMove23), (EN.Certificate.SharedKeys.v33278, maskMove24), (EN.Certificate.SharedKeys.v33306, maskMove25), (EN.Certificate.SharedKeys.v33344, maskMove26), (EN.Certificate.SharedKeys.v33413, maskMove27), (EN.Certificate.SharedKeys.v33491, maskMove28), (EN.Certificate.SharedKeys.v33557, maskMove29), (EN.Certificate.SharedKeys.v33635, maskMove30), (EN.Certificate.SharedKeys.v33713, maskMove31), (EN.Certificate.SharedKeys.v33804, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (124771) 8388608, #[(⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06227, maskMove0), (EN.Certificate.SharedKeys.v16552, maskMove81), (EN.Certificate.SharedKeys.v17323, maskMove82), (EN.Certificate.SharedKeys.v18636, maskMove83), (EN.Certificate.SharedKeys.v19608, maskMove84), (EN.Certificate.SharedKeys.v18711, maskMove100), (EN.Certificate.SharedKeys.v19729, maskMove86), (EN.Certificate.SharedKeys.v22958, maskMove87), (EN.Certificate.SharedKeys.v23331, maskMove88), (EN.Certificate.SharedKeys.v22192, maskMove2), (EN.Certificate.SharedKeys.v24327, maskMove4), (EN.Certificate.SharedKeys.v25868, maskMove6), (EN.Certificate.SharedKeys.v26842, maskMove8), (EN.Certificate.SharedKeys.v26293, maskMove10), (EN.Certificate.SharedKeys.v27065, maskMove12), (EN.Certificate.SharedKeys.v30532, maskMove14), (EN.Certificate.SharedKeys.v31031, maskMove16), (EN.Certificate.SharedKeys.v25156, maskMove34), (EN.Certificate.SharedKeys.v25373, maskMove36), (EN.Certificate.SharedKeys.v28323, maskMove38), (EN.Certificate.SharedKeys.v29015, maskMove40), (EN.Certificate.SharedKeys.v28544, maskMove42), (EN.Certificate.SharedKeys.v29215, maskMove44), (EN.Certificate.SharedKeys.v31420, maskMove46), (EN.Certificate.SharedKeys.v31783, maskMove48), (EN.Certificate.SharedKeys.v32167, maskMove18), (EN.Certificate.SharedKeys.v32655, maskMove20), (EN.Certificate.SharedKeys.v33129, maskMove22), (EN.Certificate.SharedKeys.v33279, maskMove24), (EN.Certificate.SharedKeys.v33345, maskMove26), (EN.Certificate.SharedKeys.v33492, maskMove28), (EN.Certificate.SharedKeys.v33636, maskMove30), (EN.Certificate.SharedKeys.v33805, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6530337) 67108864, #[(⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06226, maskMove0), (EN.Certificate.SharedKeys.v16961, maskMove90), (EN.Certificate.SharedKeys.v17323, maskMove82), (EN.Certificate.SharedKeys.v19437, maskMove91), (EN.Certificate.SharedKeys.v19608, maskMove84), (EN.Certificate.SharedKeys.v19507, maskMove92), (EN.Certificate.SharedKeys.v19729, maskMove86), (EN.Certificate.SharedKeys.v23243, maskMove93), (EN.Certificate.SharedKeys.v23331, maskMove88), (EN.Certificate.SharedKeys.v24214, maskMove3), (EN.Certificate.SharedKeys.v24327, maskMove4), (EN.Certificate.SharedKeys.v26599, maskMove7), (EN.Certificate.SharedKeys.v26842, maskMove8), (EN.Certificate.SharedKeys.v26985, maskMove11), (EN.Certificate.SharedKeys.v27065, maskMove12), (EN.Certificate.SharedKeys.v30977, maskMove15), (EN.Certificate.SharedKeys.v31031, maskMove16), (EN.Certificate.SharedKeys.v24917, maskMove35), (EN.Certificate.SharedKeys.v25373, maskMove36), (EN.Certificate.SharedKeys.v27848, maskMove39), (EN.Certificate.SharedKeys.v29015, maskMove40), (EN.Certificate.SharedKeys.v29083, maskMove43), (EN.Certificate.SharedKeys.v29215, maskMove44), (EN.Certificate.SharedKeys.v31732, maskMove47), (EN.Certificate.SharedKeys.v31783, maskMove48), (EN.Certificate.SharedKeys.v32589, maskMove19), (EN.Certificate.SharedKeys.v32655, maskMove20), (EN.Certificate.SharedKeys.v33201, maskMove23), (EN.Certificate.SharedKeys.v33279, maskMove24), (EN.Certificate.SharedKeys.v33414, maskMove27), (EN.Certificate.SharedKeys.v33492, maskMove28), (EN.Certificate.SharedKeys.v33714, maskMove31), (EN.Certificate.SharedKeys.v33805, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-414757) 8388608, #[(⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06225, maskMove0), (EN.Certificate.SharedKeys.v18024, maskMove96), (EN.Certificate.SharedKeys.v18636, maskMove83), (EN.Certificate.SharedKeys.v19437, maskMove91), (EN.Certificate.SharedKeys.v19608, maskMove84), (EN.Certificate.SharedKeys.v22711, maskMove97), (EN.Certificate.SharedKeys.v22958, maskMove87), (EN.Certificate.SharedKeys.v23243, maskMove93), (EN.Certificate.SharedKeys.v23331, maskMove88), (EN.Certificate.SharedKeys.v24763, maskMove5), (EN.Certificate.SharedKeys.v25868, maskMove6), (EN.Certificate.SharedKeys.v26599, maskMove7), (EN.Certificate.SharedKeys.v26842, maskMove8), (EN.Certificate.SharedKeys.v30487, maskMove13), (EN.Certificate.SharedKeys.v30532, maskMove14), (EN.Certificate.SharedKeys.v30977, maskMove15), (EN.Certificate.SharedKeys.v31031, maskMove16), (EN.Certificate.SharedKeys.v27479, maskMove37), (EN.Certificate.SharedKeys.v28323, maskMove38), (EN.Certificate.SharedKeys.v27848, maskMove39), (EN.Certificate.SharedKeys.v29015, maskMove40), (EN.Certificate.SharedKeys.v31377, maskMove45), (EN.Certificate.SharedKeys.v31420, maskMove46), (EN.Certificate.SharedKeys.v31732, maskMove47), (EN.Certificate.SharedKeys.v31783, maskMove48), (EN.Certificate.SharedKeys.v33087, maskMove21), (EN.Certificate.SharedKeys.v33129, maskMove22), (EN.Certificate.SharedKeys.v33201, maskMove23), (EN.Certificate.SharedKeys.v33279, maskMove24), (EN.Certificate.SharedKeys.v33558, maskMove29), (EN.Certificate.SharedKeys.v33636, maskMove30), (EN.Certificate.SharedKeys.v33714, maskMove31), (EN.Certificate.SharedKeys.v33805, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2844805) 67108864, #[(⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06224, maskMove0), (EN.Certificate.SharedKeys.v18433, maskMove1), (EN.Certificate.SharedKeys.v18711, maskMove2), (EN.Certificate.SharedKeys.v19507, maskMove3), (EN.Certificate.SharedKeys.v19729, maskMove4), (EN.Certificate.SharedKeys.v22711, maskMove5), (EN.Certificate.SharedKeys.v22958, maskMove6), (EN.Certificate.SharedKeys.v23243, maskMove7), (EN.Certificate.SharedKeys.v23331, maskMove8), (EN.Certificate.SharedKeys.v26071, maskMove9), (EN.Certificate.SharedKeys.v26293, maskMove10), (EN.Certificate.SharedKeys.v26985, maskMove11), (EN.Certificate.SharedKeys.v27065, maskMove12), (EN.Certificate.SharedKeys.v30487, maskMove13), (EN.Certificate.SharedKeys.v30532, maskMove14), (EN.Certificate.SharedKeys.v30977, maskMove15), (EN.Certificate.SharedKeys.v31031, maskMove16), (EN.Certificate.SharedKeys.v28434, maskMove17), (EN.Certificate.SharedKeys.v28544, maskMove18), (EN.Certificate.SharedKeys.v29083, maskMove19), (EN.Certificate.SharedKeys.v29215, maskMove20), (EN.Certificate.SharedKeys.v31377, maskMove21), (EN.Certificate.SharedKeys.v31420, maskMove22), (EN.Certificate.SharedKeys.v31732, maskMove23), (EN.Certificate.SharedKeys.v31783, maskMove24), (EN.Certificate.SharedKeys.v33307, maskMove25), (EN.Certificate.SharedKeys.v33345, maskMove26), (EN.Certificate.SharedKeys.v33414, maskMove27), (EN.Certificate.SharedKeys.v33492, maskMove28), (EN.Certificate.SharedKeys.v33558, maskMove29), (EN.Certificate.SharedKeys.v33636, maskMove30), (EN.Certificate.SharedKeys.v33714, maskMove31), (EN.Certificate.SharedKeys.v33805, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2444071) 33554432, #[(⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06223, maskMove0), (EN.Certificate.SharedKeys.v21807, maskMove33), (EN.Certificate.SharedKeys.v22192, maskMove34), (EN.Certificate.SharedKeys.v24214, maskMove35), (EN.Certificate.SharedKeys.v24327, maskMove36), (EN.Certificate.SharedKeys.v24763, maskMove37), (EN.Certificate.SharedKeys.v25868, maskMove38), (EN.Certificate.SharedKeys.v26599, maskMove39), (EN.Certificate.SharedKeys.v26842, maskMove40), (EN.Certificate.SharedKeys.v26071, maskMove9), (EN.Certificate.SharedKeys.v26293, maskMove10), (EN.Certificate.SharedKeys.v26985, maskMove11), (EN.Certificate.SharedKeys.v27065, maskMove12), (EN.Certificate.SharedKeys.v30487, maskMove13), (EN.Certificate.SharedKeys.v30532, maskMove14), (EN.Certificate.SharedKeys.v30977, maskMove15), (EN.Certificate.SharedKeys.v31031, maskMove16), (EN.Certificate.SharedKeys.v32130, maskMove41), (EN.Certificate.SharedKeys.v32167, maskMove42), (EN.Certificate.SharedKeys.v32589, maskMove43), (EN.Certificate.SharedKeys.v32655, maskMove44), (EN.Certificate.SharedKeys.v33087, maskMove45), (EN.Certificate.SharedKeys.v33129, maskMove46), (EN.Certificate.SharedKeys.v33201, maskMove47), (EN.Certificate.SharedKeys.v33279, maskMove48), (EN.Certificate.SharedKeys.v33307, maskMove25), (EN.Certificate.SharedKeys.v33345, maskMove26), (EN.Certificate.SharedKeys.v33414, maskMove27), (EN.Certificate.SharedKeys.v33492, maskMove28), (EN.Certificate.SharedKeys.v33558, maskMove29), (EN.Certificate.SharedKeys.v33636, maskMove30), (EN.Certificate.SharedKeys.v33714, maskMove31), (EN.Certificate.SharedKeys.v33805, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5593307) 33554432, #[(⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06222, maskMove0), (EN.Certificate.SharedKeys.v24697, maskMove49), (EN.Certificate.SharedKeys.v25156, maskMove50), (EN.Certificate.SharedKeys.v24917, maskMove51), (EN.Certificate.SharedKeys.v25373, maskMove52), (EN.Certificate.SharedKeys.v27479, maskMove53), (EN.Certificate.SharedKeys.v28323, maskMove54), (EN.Certificate.SharedKeys.v27848, maskMove55), (EN.Certificate.SharedKeys.v29015, maskMove56), (EN.Certificate.SharedKeys.v28434, maskMove17), (EN.Certificate.SharedKeys.v28544, maskMove18), (EN.Certificate.SharedKeys.v29083, maskMove19), (EN.Certificate.SharedKeys.v29215, maskMove20), (EN.Certificate.SharedKeys.v31377, maskMove21), (EN.Certificate.SharedKeys.v31420, maskMove22), (EN.Certificate.SharedKeys.v31732, maskMove23), (EN.Certificate.SharedKeys.v31783, maskMove24), (EN.Certificate.SharedKeys.v32130, maskMove41), (EN.Certificate.SharedKeys.v32167, maskMove42), (EN.Certificate.SharedKeys.v32589, maskMove43), (EN.Certificate.SharedKeys.v32655, maskMove44), (EN.Certificate.SharedKeys.v33087, maskMove45), (EN.Certificate.SharedKeys.v33129, maskMove46), (EN.Certificate.SharedKeys.v33201, maskMove47), (EN.Certificate.SharedKeys.v33279, maskMove48), (EN.Certificate.SharedKeys.v33307, maskMove25), (EN.Certificate.SharedKeys.v33345, maskMove26), (EN.Certificate.SharedKeys.v33414, maskMove27), (EN.Certificate.SharedKeys.v33492, maskMove28), (EN.Certificate.SharedKeys.v33558, maskMove29), (EN.Certificate.SharedKeys.v33636, maskMove30), (EN.Certificate.SharedKeys.v33714, maskMove31), (EN.Certificate.SharedKeys.v33805, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-358525) 16777216, #[(⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02570, maskMove57), (EN.Certificate.SharedKeys.v06234, maskMove58), (EN.Certificate.SharedKeys.v09622, maskMove59), (EN.Certificate.SharedKeys.v07734, maskMove60), (EN.Certificate.SharedKeys.v10443, maskMove61), (EN.Certificate.SharedKeys.v12524, maskMove62), (EN.Certificate.SharedKeys.v12839, maskMove63), (EN.Certificate.SharedKeys.v12852, maskMove64), (EN.Certificate.SharedKeys.v13637, maskMove65), (EN.Certificate.SharedKeys.v10299, maskMove66), (EN.Certificate.SharedKeys.v13483, maskMove67), (EN.Certificate.SharedKeys.v11140, maskMove68), (EN.Certificate.SharedKeys.v13858, maskMove69), (EN.Certificate.SharedKeys.v14660, maskMove70), (EN.Certificate.SharedKeys.v14735, maskMove71), (EN.Certificate.SharedKeys.v14763, maskMove72), (EN.Certificate.SharedKeys.v15052, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2015) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02577, maskMove57), (EN.Certificate.SharedKeys.v05522, maskMove74), (EN.Certificate.SharedKeys.v07633, maskMove75), (EN.Certificate.SharedKeys.v09641, maskMove76), (EN.Certificate.SharedKeys.v10427, maskMove77), (EN.Certificate.SharedKeys.v07734, maskMove60), (EN.Certificate.SharedKeys.v10443, maskMove61), (EN.Certificate.SharedKeys.v12852, maskMove64), (EN.Certificate.SharedKeys.v13637, maskMove65), (EN.Certificate.SharedKeys.v09894, maskMove78), (EN.Certificate.SharedKeys.v13042, maskMove79), (EN.Certificate.SharedKeys.v13473, maskMove80), (EN.Certificate.SharedKeys.v13847, maskMove81), (EN.Certificate.SharedKeys.v11140, maskMove68), (EN.Certificate.SharedKeys.v13858, maskMove69), (EN.Certificate.SharedKeys.v14763, maskMove72), (EN.Certificate.SharedKeys.v15052, maskMove73)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-988455) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02582, maskMove57), (EN.Certificate.SharedKeys.v05500, maskMove82), (EN.Certificate.SharedKeys.v07633, maskMove75), (EN.Certificate.SharedKeys.v07725, maskMove83), (EN.Certificate.SharedKeys.v10427, maskMove77), (EN.Certificate.SharedKeys.v09622, maskMove59), (EN.Certificate.SharedKeys.v10443, maskMove61), (EN.Certificate.SharedKeys.v12839, maskMove63), (EN.Certificate.SharedKeys.v13637, maskMove65), (EN.Certificate.SharedKeys.v09864, maskMove84), (EN.Certificate.SharedKeys.v13042, maskMove79), (EN.Certificate.SharedKeys.v11129, maskMove85), (EN.Certificate.SharedKeys.v13847, maskMove81), (EN.Certificate.SharedKeys.v13483, maskMove67), (EN.Certificate.SharedKeys.v13858, maskMove69), (EN.Certificate.SharedKeys.v14735, maskMove71), (EN.Certificate.SharedKeys.v15052, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-84591) 8388608, #[(⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02569, maskMove57), (EN.Certificate.SharedKeys.v08303, maskMove86), (EN.Certificate.SharedKeys.v09864, maskMove84), (EN.Certificate.SharedKeys.v09894, maskMove78), (EN.Certificate.SharedKeys.v13042, maskMove79), (EN.Certificate.SharedKeys.v10381, maskMove87), (EN.Certificate.SharedKeys.v11129, maskMove85), (EN.Certificate.SharedKeys.v13473, maskMove80), (EN.Certificate.SharedKeys.v13847, maskMove81), (EN.Certificate.SharedKeys.v10299, maskMove66), (EN.Certificate.SharedKeys.v13483, maskMove67), (EN.Certificate.SharedKeys.v11140, maskMove68), (EN.Certificate.SharedKeys.v13858, maskMove69), (EN.Certificate.SharedKeys.v14660, maskMove70), (EN.Certificate.SharedKeys.v14735, maskMove71), (EN.Certificate.SharedKeys.v14763, maskMove72), (EN.Certificate.SharedKeys.v15052, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1782059) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02573, maskMove57), (EN.Certificate.SharedKeys.v06349, maskMove88), (EN.Certificate.SharedKeys.v07725, maskMove83), (EN.Certificate.SharedKeys.v09641, maskMove76), (EN.Certificate.SharedKeys.v10427, maskMove77), (EN.Certificate.SharedKeys.v12524, maskMove62), (EN.Certificate.SharedKeys.v12839, maskMove63), (EN.Certificate.SharedKeys.v12852, maskMove64), (EN.Certificate.SharedKeys.v13637, maskMove65), (EN.Certificate.SharedKeys.v10381, maskMove87), (EN.Certificate.SharedKeys.v11129, maskMove85), (EN.Certificate.SharedKeys.v13473, maskMove80), (EN.Certificate.SharedKeys.v13847, maskMove81), (EN.Certificate.SharedKeys.v14660, maskMove70), (EN.Certificate.SharedKeys.v14735, maskMove71), (EN.Certificate.SharedKeys.v14763, maskMove72), (EN.Certificate.SharedKeys.v15052, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-499709) 16777216, #[(⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06234, maskMove0), (EN.Certificate.SharedKeys.v16553, maskMove89), (EN.Certificate.SharedKeys.v17324, maskMove90), (EN.Certificate.SharedKeys.v18637, maskMove91), (EN.Certificate.SharedKeys.v19609, maskMove92), (EN.Certificate.SharedKeys.v18713, maskMove2), (EN.Certificate.SharedKeys.v19731, maskMove4), (EN.Certificate.SharedKeys.v22959, maskMove6), (EN.Certificate.SharedKeys.v23332, maskMove8), (EN.Certificate.SharedKeys.v22195, maskMove34), (EN.Certificate.SharedKeys.v24328, maskMove36), (EN.Certificate.SharedKeys.v25869, maskMove38), (EN.Certificate.SharedKeys.v26843, maskMove40), (EN.Certificate.SharedKeys.v26296, maskMove10), (EN.Certificate.SharedKeys.v27068, maskMove12), (EN.Certificate.SharedKeys.v30536, maskMove14), (EN.Certificate.SharedKeys.v31036, maskMove16), (EN.Certificate.SharedKeys.v25166, maskMove50), (EN.Certificate.SharedKeys.v25366, maskMove93), (EN.Certificate.SharedKeys.v28325, maskMove54), (EN.Certificate.SharedKeys.v29007, maskMove94), (EN.Certificate.SharedKeys.v28547, maskMove18), (EN.Certificate.SharedKeys.v29219, maskMove20), (EN.Certificate.SharedKeys.v31424, maskMove22), (EN.Certificate.SharedKeys.v31788, maskMove24), (EN.Certificate.SharedKeys.v32170, maskMove42), (EN.Certificate.SharedKeys.v32659, maskMove44), (EN.Certificate.SharedKeys.v33133, maskMove46), (EN.Certificate.SharedKeys.v33280, maskMove48), (EN.Certificate.SharedKeys.v33350, maskMove26), (EN.Certificate.SharedKeys.v33493, maskMove28), (EN.Certificate.SharedKeys.v33637, maskMove30), (EN.Certificate.SharedKeys.v33806, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1171851) 33554432, #[(⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06233, maskMove0), (EN.Certificate.SharedKeys.v16937, maskMove95), (EN.Certificate.SharedKeys.v17324, maskMove90), (EN.Certificate.SharedKeys.v19438, maskMove96), (EN.Certificate.SharedKeys.v19609, maskMove92), (EN.Certificate.SharedKeys.v19509, maskMove3), (EN.Certificate.SharedKeys.v19731, maskMove4), (EN.Certificate.SharedKeys.v23244, maskMove7), (EN.Certificate.SharedKeys.v23332, maskMove8), (EN.Certificate.SharedKeys.v24215, maskMove35), (EN.Certificate.SharedKeys.v24328, maskMove36), (EN.Certificate.SharedKeys.v26600, maskMove39), (EN.Certificate.SharedKeys.v26843, maskMove40), (EN.Certificate.SharedKeys.v26988, maskMove11), (EN.Certificate.SharedKeys.v27068, maskMove12), (EN.Certificate.SharedKeys.v30979, maskMove15), (EN.Certificate.SharedKeys.v31036, maskMove16), (EN.Certificate.SharedKeys.v24890, maskMove51), (EN.Certificate.SharedKeys.v25366, maskMove93), (EN.Certificate.SharedKeys.v27817, maskMove55), (EN.Certificate.SharedKeys.v29007, maskMove94), (EN.Certificate.SharedKeys.v29087, maskMove19), (EN.Certificate.SharedKeys.v29219, maskMove20), (EN.Certificate.SharedKeys.v31734, maskMove23), (EN.Certificate.SharedKeys.v31788, maskMove24), (EN.Certificate.SharedKeys.v32593, maskMove43), (EN.Certificate.SharedKeys.v32659, maskMove44), (EN.Certificate.SharedKeys.v33202, maskMove47), (EN.Certificate.SharedKeys.v33280, maskMove48), (EN.Certificate.SharedKeys.v33415, maskMove27), (EN.Certificate.SharedKeys.v33493, maskMove28), (EN.Certificate.SharedKeys.v33715, maskMove31), (EN.Certificate.SharedKeys.v33806, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1013935) 67108864, #[(⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06232, maskMove0), (EN.Certificate.SharedKeys.v18020, maskMove97), (EN.Certificate.SharedKeys.v18637, maskMove91), (EN.Certificate.SharedKeys.v19438, maskMove96), (EN.Certificate.SharedKeys.v19609, maskMove92), (EN.Certificate.SharedKeys.v22712, maskMove5), (EN.Certificate.SharedKeys.v22959, maskMove6), (EN.Certificate.SharedKeys.v23244, maskMove7), (EN.Certificate.SharedKeys.v23332, maskMove8), (EN.Certificate.SharedKeys.v24757, maskMove37), (EN.Certificate.SharedKeys.v25869, maskMove38), (EN.Certificate.SharedKeys.v26600, maskMove39), (EN.Certificate.SharedKeys.v26843, maskMove40), (EN.Certificate.SharedKeys.v30488, maskMove13), (EN.Certificate.SharedKeys.v30536, maskMove14), (EN.Certificate.SharedKeys.v30979, maskMove15), (EN.Certificate.SharedKeys.v31036, maskMove16), (EN.Certificate.SharedKeys.v27466, maskMove53), (EN.Certificate.SharedKeys.v28325, maskMove54), (EN.Certificate.SharedKeys.v27817, maskMove55), (EN.Certificate.SharedKeys.v29007, maskMove94), (EN.Certificate.SharedKeys.v31378, maskMove21), (EN.Certificate.SharedKeys.v31424, maskMove22), (EN.Certificate.SharedKeys.v31734, maskMove23), (EN.Certificate.SharedKeys.v31788, maskMove24), (EN.Certificate.SharedKeys.v33091, maskMove45), (EN.Certificate.SharedKeys.v33133, maskMove46), (EN.Certificate.SharedKeys.v33202, maskMove47), (EN.Certificate.SharedKeys.v33280, maskMove48), (EN.Certificate.SharedKeys.v33559, maskMove29), (EN.Certificate.SharedKeys.v33637, maskMove30), (EN.Certificate.SharedKeys.v33715, maskMove31), (EN.Certificate.SharedKeys.v33806, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-902145) 67108864, #[(⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06231, maskMove0), (EN.Certificate.SharedKeys.v18437, maskMove1), (EN.Certificate.SharedKeys.v18713, maskMove2), (EN.Certificate.SharedKeys.v19509, maskMove3), (EN.Certificate.SharedKeys.v19731, maskMove4), (EN.Certificate.SharedKeys.v22712, maskMove5), (EN.Certificate.SharedKeys.v22959, maskMove6), (EN.Certificate.SharedKeys.v23244, maskMove7), (EN.Certificate.SharedKeys.v23332, maskMove8), (EN.Certificate.SharedKeys.v26076, maskMove9), (EN.Certificate.SharedKeys.v26296, maskMove10), (EN.Certificate.SharedKeys.v26988, maskMove11), (EN.Certificate.SharedKeys.v27068, maskMove12), (EN.Certificate.SharedKeys.v30488, maskMove13), (EN.Certificate.SharedKeys.v30536, maskMove14), (EN.Certificate.SharedKeys.v30979, maskMove15), (EN.Certificate.SharedKeys.v31036, maskMove16), (EN.Certificate.SharedKeys.v28437, maskMove17), (EN.Certificate.SharedKeys.v28547, maskMove18), (EN.Certificate.SharedKeys.v29087, maskMove19), (EN.Certificate.SharedKeys.v29219, maskMove20), (EN.Certificate.SharedKeys.v31378, maskMove21), (EN.Certificate.SharedKeys.v31424, maskMove22), (EN.Certificate.SharedKeys.v31734, maskMove23), (EN.Certificate.SharedKeys.v31788, maskMove24), (EN.Certificate.SharedKeys.v33312, maskMove25), (EN.Certificate.SharedKeys.v33350, maskMove26), (EN.Certificate.SharedKeys.v33415, maskMove27), (EN.Certificate.SharedKeys.v33493, maskMove28), (EN.Certificate.SharedKeys.v33559, maskMove29), (EN.Certificate.SharedKeys.v33637, maskMove30), (EN.Certificate.SharedKeys.v33715, maskMove31), (EN.Certificate.SharedKeys.v33806, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (269367) 67108864, #[(⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06230, maskMove0), (EN.Certificate.SharedKeys.v21810, maskMove33), (EN.Certificate.SharedKeys.v22195, maskMove34), (EN.Certificate.SharedKeys.v24215, maskMove35), (EN.Certificate.SharedKeys.v24328, maskMove36), (EN.Certificate.SharedKeys.v24757, maskMove37), (EN.Certificate.SharedKeys.v25869, maskMove38), (EN.Certificate.SharedKeys.v26600, maskMove39), (EN.Certificate.SharedKeys.v26843, maskMove40), (EN.Certificate.SharedKeys.v26076, maskMove9), (EN.Certificate.SharedKeys.v26296, maskMove10), (EN.Certificate.SharedKeys.v26988, maskMove11), (EN.Certificate.SharedKeys.v27068, maskMove12), (EN.Certificate.SharedKeys.v30488, maskMove13), (EN.Certificate.SharedKeys.v30536, maskMove14), (EN.Certificate.SharedKeys.v30979, maskMove15), (EN.Certificate.SharedKeys.v31036, maskMove16), (EN.Certificate.SharedKeys.v32133, maskMove41), (EN.Certificate.SharedKeys.v32170, maskMove42), (EN.Certificate.SharedKeys.v32593, maskMove43), (EN.Certificate.SharedKeys.v32659, maskMove44), (EN.Certificate.SharedKeys.v33091, maskMove45), (EN.Certificate.SharedKeys.v33133, maskMove46), (EN.Certificate.SharedKeys.v33202, maskMove47), (EN.Certificate.SharedKeys.v33280, maskMove48), (EN.Certificate.SharedKeys.v33312, maskMove25), (EN.Certificate.SharedKeys.v33350, maskMove26), (EN.Certificate.SharedKeys.v33415, maskMove27), (EN.Certificate.SharedKeys.v33493, maskMove28), (EN.Certificate.SharedKeys.v33559, maskMove29), (EN.Certificate.SharedKeys.v33637, maskMove30), (EN.Certificate.SharedKeys.v33715, maskMove31), (EN.Certificate.SharedKeys.v33806, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-426851) 16777216, #[(⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06229, maskMove0), (EN.Certificate.SharedKeys.v24679, maskMove49), (EN.Certificate.SharedKeys.v25166, maskMove50), (EN.Certificate.SharedKeys.v24890, maskMove51), (EN.Certificate.SharedKeys.v25366, maskMove93), (EN.Certificate.SharedKeys.v27466, maskMove53), (EN.Certificate.SharedKeys.v28325, maskMove54), (EN.Certificate.SharedKeys.v27817, maskMove55), (EN.Certificate.SharedKeys.v29007, maskMove94), (EN.Certificate.SharedKeys.v28437, maskMove17), (EN.Certificate.SharedKeys.v28547, maskMove18), (EN.Certificate.SharedKeys.v29087, maskMove19), (EN.Certificate.SharedKeys.v29219, maskMove20), (EN.Certificate.SharedKeys.v31378, maskMove21), (EN.Certificate.SharedKeys.v31424, maskMove22), (EN.Certificate.SharedKeys.v31734, maskMove23), (EN.Certificate.SharedKeys.v31788, maskMove24), (EN.Certificate.SharedKeys.v32133, maskMove41), (EN.Certificate.SharedKeys.v32170, maskMove42), (EN.Certificate.SharedKeys.v32593, maskMove43), (EN.Certificate.SharedKeys.v32659, maskMove44), (EN.Certificate.SharedKeys.v33091, maskMove45), (EN.Certificate.SharedKeys.v33133, maskMove46), (EN.Certificate.SharedKeys.v33202, maskMove47), (EN.Certificate.SharedKeys.v33280, maskMove48), (EN.Certificate.SharedKeys.v33312, maskMove25), (EN.Certificate.SharedKeys.v33350, maskMove26), (EN.Certificate.SharedKeys.v33415, maskMove27), (EN.Certificate.SharedKeys.v33493, maskMove28), (EN.Certificate.SharedKeys.v33559, maskMove29), (EN.Certificate.SharedKeys.v33637, maskMove30), (EN.Certificate.SharedKeys.v33715, maskMove31), (EN.Certificate.SharedKeys.v33806, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3014397) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02680, maskMove57), (EN.Certificate.SharedKeys.v06241, maskMove58), (EN.Certificate.SharedKeys.v09664, maskMove98), (EN.Certificate.SharedKeys.v07766, maskMove60), (EN.Certificate.SharedKeys.v10590, maskMove61), (EN.Certificate.SharedKeys.v12562, maskMove62), (EN.Certificate.SharedKeys.v12904, maskMove63), (EN.Certificate.SharedKeys.v12938, maskMove64), (EN.Certificate.SharedKeys.v13743, maskMove65), (EN.Certificate.SharedKeys.v10292, maskMove66), (EN.Certificate.SharedKeys.v13490, maskMove99), (EN.Certificate.SharedKeys.v11100, maskMove68), (EN.Certificate.SharedKeys.v13912, maskMove69), (EN.Certificate.SharedKeys.v14674, maskMove100), (EN.Certificate.SharedKeys.v14852, maskMove71), (EN.Certificate.SharedKeys.v14809, maskMove72), (EN.Certificate.SharedKeys.v15090, maskMove73)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1039353) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02687, maskMove57), (EN.Certificate.SharedKeys.v05599, maskMove74), (EN.Certificate.SharedKeys.v07668, maskMove75), (EN.Certificate.SharedKeys.v09695, maskMove101), (EN.Certificate.SharedKeys.v10560, maskMove77), (EN.Certificate.SharedKeys.v07766, maskMove60), (EN.Certificate.SharedKeys.v10590, maskMove61), (EN.Certificate.SharedKeys.v12938, maskMove64), (EN.Certificate.SharedKeys.v13743, maskMove65), (EN.Certificate.SharedKeys.v09845, maskMove78), (EN.Certificate.SharedKeys.v13080, maskMove102), (EN.Certificate.SharedKeys.v13586, maskMove80), (EN.Certificate.SharedKeys.v13959, maskMove81), (EN.Certificate.SharedKeys.v11100, maskMove68), (EN.Certificate.SharedKeys.v13912, maskMove69), (EN.Certificate.SharedKeys.v14809, maskMove72), (EN.Certificate.SharedKeys.v15090, maskMove73)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-165259) 33554432, #[(⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02692, maskMove0), (EN.Certificate.SharedKeys.v05570, maskMove1), (EN.Certificate.SharedKeys.v07668, maskMove2), (EN.Certificate.SharedKeys.v07817, maskMove3), (EN.Certificate.SharedKeys.v10560, maskMove4), (EN.Certificate.SharedKeys.v09664, maskMove5), (EN.Certificate.SharedKeys.v10590, maskMove6), (EN.Certificate.SharedKeys.v12904, maskMove7), (EN.Certificate.SharedKeys.v13743, maskMove8), (EN.Certificate.SharedKeys.v09920, maskMove9), (EN.Certificate.SharedKeys.v13080, maskMove10), (EN.Certificate.SharedKeys.v11190, maskMove11), (EN.Certificate.SharedKeys.v13959, maskMove12), (EN.Certificate.SharedKeys.v13490, maskMove13), (EN.Certificate.SharedKeys.v13912, maskMove14), (EN.Certificate.SharedKeys.v14852, maskMove15), (EN.Certificate.SharedKeys.v15090, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (133581) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02679, maskMove0), (EN.Certificate.SharedKeys.v08264, maskMove17), (EN.Certificate.SharedKeys.v09920, maskMove9), (EN.Certificate.SharedKeys.v09845, maskMove18), (EN.Certificate.SharedKeys.v13080, maskMove10), (EN.Certificate.SharedKeys.v10394, maskMove19), (EN.Certificate.SharedKeys.v11190, maskMove11), (EN.Certificate.SharedKeys.v13586, maskMove20), (EN.Certificate.SharedKeys.v13959, maskMove12), (EN.Certificate.SharedKeys.v10292, maskMove21), (EN.Certificate.SharedKeys.v13490, maskMove13), (EN.Certificate.SharedKeys.v11100, maskMove22), (EN.Certificate.SharedKeys.v13912, maskMove14), (EN.Certificate.SharedKeys.v14674, maskMove23), (EN.Certificate.SharedKeys.v14852, maskMove15), (EN.Certificate.SharedKeys.v14809, maskMove24), (EN.Certificate.SharedKeys.v15090, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (717977) 33554432, #[(⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02683, maskMove0), (EN.Certificate.SharedKeys.v06391, maskMove25), (EN.Certificate.SharedKeys.v07817, maskMove3), (EN.Certificate.SharedKeys.v09695, maskMove26), (EN.Certificate.SharedKeys.v10560, maskMove4), (EN.Certificate.SharedKeys.v12562, maskMove27), (EN.Certificate.SharedKeys.v12904, maskMove7), (EN.Certificate.SharedKeys.v12938, maskMove28), (EN.Certificate.SharedKeys.v13743, maskMove8), (EN.Certificate.SharedKeys.v10394, maskMove19), (EN.Certificate.SharedKeys.v11190, maskMove11), (EN.Certificate.SharedKeys.v13586, maskMove20), (EN.Certificate.SharedKeys.v13959, maskMove12), (EN.Certificate.SharedKeys.v14674, maskMove23), (EN.Certificate.SharedKeys.v14852, maskMove15), (EN.Certificate.SharedKeys.v14809, maskMove24), (EN.Certificate.SharedKeys.v15090, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-709943) 16777216, #[(⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06241, maskMove29), (EN.Certificate.SharedKeys.v16554, maskMove30), (EN.Certificate.SharedKeys.v17325, maskMove31), (EN.Certificate.SharedKeys.v18640, maskMove32), (EN.Certificate.SharedKeys.v19611, maskMove33), (EN.Certificate.SharedKeys.v18712, maskMove34), (EN.Certificate.SharedKeys.v19730, maskMove35), (EN.Certificate.SharedKeys.v22960, maskMove36), (EN.Certificate.SharedKeys.v23334, maskMove37), (EN.Certificate.SharedKeys.v22196, maskMove38), (EN.Certificate.SharedKeys.v24330, maskMove39), (EN.Certificate.SharedKeys.v25873, maskMove40), (EN.Certificate.SharedKeys.v26846, maskMove41), (EN.Certificate.SharedKeys.v26294, maskMove42), (EN.Certificate.SharedKeys.v27067, maskMove43), (EN.Certificate.SharedKeys.v30537, maskMove44), (EN.Certificate.SharedKeys.v31037, maskMove45), (EN.Certificate.SharedKeys.v25167, maskMove46), (EN.Certificate.SharedKeys.v25376, maskMove47), (EN.Certificate.SharedKeys.v28326, maskMove48), (EN.Certificate.SharedKeys.v29018, maskMove49), (EN.Certificate.SharedKeys.v28546, maskMove50), (EN.Certificate.SharedKeys.v29218, maskMove51), (EN.Certificate.SharedKeys.v31425, maskMove52), (EN.Certificate.SharedKeys.v31789, maskMove53), (EN.Certificate.SharedKeys.v32171, maskMove54), (EN.Certificate.SharedKeys.v32660, maskMove55), (EN.Certificate.SharedKeys.v33134, maskMove56), (EN.Certificate.SharedKeys.v33281, maskMove57), (EN.Certificate.SharedKeys.v33349, maskMove58), (EN.Certificate.SharedKeys.v33494, maskMove59), (EN.Certificate.SharedKeys.v33638, maskMove60), (EN.Certificate.SharedKeys.v33807, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2835049) 67108864, #[(⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06240, maskMove29), (EN.Certificate.SharedKeys.v16944, maskMove62), (EN.Certificate.SharedKeys.v17325, maskMove31), (EN.Certificate.SharedKeys.v19439, maskMove63), (EN.Certificate.SharedKeys.v19611, maskMove33), (EN.Certificate.SharedKeys.v19508, maskMove64), (EN.Certificate.SharedKeys.v19730, maskMove35), (EN.Certificate.SharedKeys.v23245, maskMove65), (EN.Certificate.SharedKeys.v23334, maskMove37), (EN.Certificate.SharedKeys.v24218, maskMove66), (EN.Certificate.SharedKeys.v24330, maskMove39), (EN.Certificate.SharedKeys.v26603, maskMove67), (EN.Certificate.SharedKeys.v26846, maskMove41), (EN.Certificate.SharedKeys.v26987, maskMove68), (EN.Certificate.SharedKeys.v27067, maskMove43), (EN.Certificate.SharedKeys.v30980, maskMove69), (EN.Certificate.SharedKeys.v31037, maskMove45), (EN.Certificate.SharedKeys.v24905, maskMove70), (EN.Certificate.SharedKeys.v25376, maskMove47), (EN.Certificate.SharedKeys.v27834, maskMove71), (EN.Certificate.SharedKeys.v29018, maskMove49), (EN.Certificate.SharedKeys.v29086, maskMove72), (EN.Certificate.SharedKeys.v29218, maskMove51), (EN.Certificate.SharedKeys.v31735, maskMove73), (EN.Certificate.SharedKeys.v31789, maskMove53), (EN.Certificate.SharedKeys.v32594, maskMove74), (EN.Certificate.SharedKeys.v32660, maskMove55), (EN.Certificate.SharedKeys.v33203, maskMove75), (EN.Certificate.SharedKeys.v33281, maskMove57), (EN.Certificate.SharedKeys.v33416, maskMove76), (EN.Certificate.SharedKeys.v33494, maskMove59), (EN.Certificate.SharedKeys.v33716, maskMove77), (EN.Certificate.SharedKeys.v33807, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6446837) 67108864, #[(⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06239, maskMove29), (EN.Certificate.SharedKeys.v18026, maskMove78), (EN.Certificate.SharedKeys.v18640, maskMove32), (EN.Certificate.SharedKeys.v19439, maskMove63), (EN.Certificate.SharedKeys.v19611, maskMove33), (EN.Certificate.SharedKeys.v22713, maskMove79), (EN.Certificate.SharedKeys.v22960, maskMove36), (EN.Certificate.SharedKeys.v23245, maskMove65), (EN.Certificate.SharedKeys.v23334, maskMove37), (EN.Certificate.SharedKeys.v24764, maskMove80), (EN.Certificate.SharedKeys.v25873, maskMove40), (EN.Certificate.SharedKeys.v26603, maskMove67), (EN.Certificate.SharedKeys.v26846, maskMove41), (EN.Certificate.SharedKeys.v30489, maskMove81), (EN.Certificate.SharedKeys.v30537, maskMove44), (EN.Certificate.SharedKeys.v30980, maskMove69), (EN.Certificate.SharedKeys.v31037, maskMove45), (EN.Certificate.SharedKeys.v27478, maskMove82), (EN.Certificate.SharedKeys.v28326, maskMove48), (EN.Certificate.SharedKeys.v27834, maskMove71), (EN.Certificate.SharedKeys.v29018, maskMove49), (EN.Certificate.SharedKeys.v31379, maskMove83), (EN.Certificate.SharedKeys.v31425, maskMove52), (EN.Certificate.SharedKeys.v31735, maskMove73), (EN.Certificate.SharedKeys.v31789, maskMove53), (EN.Certificate.SharedKeys.v33092, maskMove84), (EN.Certificate.SharedKeys.v33134, maskMove56), (EN.Certificate.SharedKeys.v33203, maskMove75), (EN.Certificate.SharedKeys.v33281, maskMove57), (EN.Certificate.SharedKeys.v33560, maskMove85), (EN.Certificate.SharedKeys.v33638, maskMove60), (EN.Certificate.SharedKeys.v33716, maskMove77), (EN.Certificate.SharedKeys.v33807, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-729367) 8388608, #[(⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06238, maskMove29), (EN.Certificate.SharedKeys.v18434, maskMove86), (EN.Certificate.SharedKeys.v18712, maskMove34), (EN.Certificate.SharedKeys.v19508, maskMove64), (EN.Certificate.SharedKeys.v19730, maskMove35), (EN.Certificate.SharedKeys.v22713, maskMove79), (EN.Certificate.SharedKeys.v22960, maskMove36), (EN.Certificate.SharedKeys.v23245, maskMove65), (EN.Certificate.SharedKeys.v23334, maskMove37), (EN.Certificate.SharedKeys.v26072, maskMove87), (EN.Certificate.SharedKeys.v26294, maskMove42), (EN.Certificate.SharedKeys.v26987, maskMove68), (EN.Certificate.SharedKeys.v27067, maskMove43), (EN.Certificate.SharedKeys.v30489, maskMove81), (EN.Certificate.SharedKeys.v30537, maskMove44), (EN.Certificate.SharedKeys.v30980, maskMove69), (EN.Certificate.SharedKeys.v31037, maskMove45), (EN.Certificate.SharedKeys.v28436, maskMove88), (EN.Certificate.SharedKeys.v28546, maskMove50), (EN.Certificate.SharedKeys.v29086, maskMove72), (EN.Certificate.SharedKeys.v29218, maskMove51), (EN.Certificate.SharedKeys.v31379, maskMove83), (EN.Certificate.SharedKeys.v31425, maskMove52), (EN.Certificate.SharedKeys.v31735, maskMove73), (EN.Certificate.SharedKeys.v31789, maskMove53), (EN.Certificate.SharedKeys.v33311, maskMove89), (EN.Certificate.SharedKeys.v33349, maskMove58), (EN.Certificate.SharedKeys.v33416, maskMove76), (EN.Certificate.SharedKeys.v33494, maskMove59), (EN.Certificate.SharedKeys.v33560, maskMove85), (EN.Certificate.SharedKeys.v33638, maskMove60), (EN.Certificate.SharedKeys.v33716, maskMove77), (EN.Certificate.SharedKeys.v33807, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4130929) 33554432, #[(⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06237, maskMove29), (EN.Certificate.SharedKeys.v21811, maskMove90), (EN.Certificate.SharedKeys.v22196, maskMove38), (EN.Certificate.SharedKeys.v24218, maskMove66), (EN.Certificate.SharedKeys.v24330, maskMove39), (EN.Certificate.SharedKeys.v24764, maskMove80), (EN.Certificate.SharedKeys.v25873, maskMove40), (EN.Certificate.SharedKeys.v26603, maskMove67), (EN.Certificate.SharedKeys.v26846, maskMove41), (EN.Certificate.SharedKeys.v26072, maskMove87), (EN.Certificate.SharedKeys.v26294, maskMove42), (EN.Certificate.SharedKeys.v26987, maskMove68), (EN.Certificate.SharedKeys.v27067, maskMove43), (EN.Certificate.SharedKeys.v30489, maskMove81), (EN.Certificate.SharedKeys.v30537, maskMove44), (EN.Certificate.SharedKeys.v30980, maskMove69), (EN.Certificate.SharedKeys.v31037, maskMove45), (EN.Certificate.SharedKeys.v32134, maskMove91), (EN.Certificate.SharedKeys.v32171, maskMove54), (EN.Certificate.SharedKeys.v32594, maskMove74), (EN.Certificate.SharedKeys.v32660, maskMove55), (EN.Certificate.SharedKeys.v33092, maskMove84), (EN.Certificate.SharedKeys.v33134, maskMove56), (EN.Certificate.SharedKeys.v33203, maskMove75), (EN.Certificate.SharedKeys.v33281, maskMove57), (EN.Certificate.SharedKeys.v33311, maskMove89), (EN.Certificate.SharedKeys.v33349, maskMove58), (EN.Certificate.SharedKeys.v33416, maskMove76), (EN.Certificate.SharedKeys.v33494, maskMove59), (EN.Certificate.SharedKeys.v33560, maskMove85), (EN.Certificate.SharedKeys.v33638, maskMove60), (EN.Certificate.SharedKeys.v33716, maskMove77), (EN.Certificate.SharedKeys.v33807, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2275765) 33554432, #[(⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06236, maskMove29), (EN.Certificate.SharedKeys.v24686, maskMove92), (EN.Certificate.SharedKeys.v25167, maskMove46), (EN.Certificate.SharedKeys.v24905, maskMove70), (EN.Certificate.SharedKeys.v25376, maskMove47), (EN.Certificate.SharedKeys.v27478, maskMove82), (EN.Certificate.SharedKeys.v28326, maskMove48), (EN.Certificate.SharedKeys.v27834, maskMove71), (EN.Certificate.SharedKeys.v29018, maskMove49), (EN.Certificate.SharedKeys.v28436, maskMove88), (EN.Certificate.SharedKeys.v28546, maskMove50), (EN.Certificate.SharedKeys.v29086, maskMove72), (EN.Certificate.SharedKeys.v29218, maskMove51), (EN.Certificate.SharedKeys.v31379, maskMove83), (EN.Certificate.SharedKeys.v31425, maskMove52), (EN.Certificate.SharedKeys.v31735, maskMove73), (EN.Certificate.SharedKeys.v31789, maskMove53), (EN.Certificate.SharedKeys.v32134, maskMove91), (EN.Certificate.SharedKeys.v32171, maskMove54), (EN.Certificate.SharedKeys.v32594, maskMove74), (EN.Certificate.SharedKeys.v32660, maskMove55), (EN.Certificate.SharedKeys.v33092, maskMove84), (EN.Certificate.SharedKeys.v33134, maskMove56), (EN.Certificate.SharedKeys.v33203, maskMove75), (EN.Certificate.SharedKeys.v33281, maskMove57), (EN.Certificate.SharedKeys.v33311, maskMove89), (EN.Certificate.SharedKeys.v33349, maskMove58), (EN.Certificate.SharedKeys.v33416, maskMove76), (EN.Certificate.SharedKeys.v33494, maskMove59), (EN.Certificate.SharedKeys.v33560, maskMove85), (EN.Certificate.SharedKeys.v33638, maskMove60), (EN.Certificate.SharedKeys.v33716, maskMove77), (EN.Certificate.SharedKeys.v33807, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1656801) 33554432, #[(⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02667, maskMove0), (EN.Certificate.SharedKeys.v06248, maskMove93), (EN.Certificate.SharedKeys.v09657, maskMove5), (EN.Certificate.SharedKeys.v07799, maskMove94), (EN.Certificate.SharedKeys.v10548, maskMove6), (EN.Certificate.SharedKeys.v12558, maskMove27), (EN.Certificate.SharedKeys.v12897, maskMove7), (EN.Certificate.SharedKeys.v12898, maskMove28), (EN.Certificate.SharedKeys.v13738, maskMove8), (EN.Certificate.SharedKeys.v10306, maskMove21), (EN.Certificate.SharedKeys.v13497, maskMove13), (EN.Certificate.SharedKeys.v11181, maskMove22), (EN.Certificate.SharedKeys.v13944, maskMove14), (EN.Certificate.SharedKeys.v14682, maskMove95), (EN.Certificate.SharedKeys.v14838, maskMove15), (EN.Certificate.SharedKeys.v14841, maskMove24), (EN.Certificate.SharedKeys.v15085, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1385559) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02671, maskMove0), (EN.Certificate.SharedKeys.v05564, maskMove96), (EN.Certificate.SharedKeys.v07663, maskMove2), (EN.Certificate.SharedKeys.v09655, maskMove26), (EN.Certificate.SharedKeys.v10546, maskMove4), (EN.Certificate.SharedKeys.v07799, maskMove94), (EN.Certificate.SharedKeys.v10548, maskMove6), (EN.Certificate.SharedKeys.v12898, maskMove28), (EN.Certificate.SharedKeys.v13738, maskMove8), (EN.Certificate.SharedKeys.v09936, maskMove18), (EN.Certificate.SharedKeys.v13112, maskMove97), (EN.Certificate.SharedKeys.v13492, maskMove98), (EN.Certificate.SharedKeys.v13940, maskMove12), (EN.Certificate.SharedKeys.v11181, maskMove22), (EN.Certificate.SharedKeys.v13944, maskMove14), (EN.Certificate.SharedKeys.v14841, maskMove24), (EN.Certificate.SharedKeys.v15085, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-21827) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02672, maskMove99), (EN.Certificate.SharedKeys.v05563, maskMove1), (EN.Certificate.SharedKeys.v07663, maskMove2), (EN.Certificate.SharedKeys.v07796, maskMove3), (EN.Certificate.SharedKeys.v10546, maskMove4), (EN.Certificate.SharedKeys.v09657, maskMove5), (EN.Certificate.SharedKeys.v10548, maskMove6), (EN.Certificate.SharedKeys.v12897, maskMove7), (EN.Certificate.SharedKeys.v13738, maskMove8), (EN.Certificate.SharedKeys.v09934, maskMove9), (EN.Certificate.SharedKeys.v13112, maskMove97), (EN.Certificate.SharedKeys.v11177, maskMove11), (EN.Certificate.SharedKeys.v13940, maskMove12), (EN.Certificate.SharedKeys.v13497, maskMove13), (EN.Certificate.SharedKeys.v13944, maskMove14), (EN.Certificate.SharedKeys.v14838, maskMove15), (EN.Certificate.SharedKeys.v15085, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-672159) 33554432, #[(⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02666, maskMove0), (EN.Certificate.SharedKeys.v08322, maskMove100), (EN.Certificate.SharedKeys.v09934, maskMove9), (EN.Certificate.SharedKeys.v09936, maskMove18), (EN.Certificate.SharedKeys.v13112, maskMove97), (EN.Certificate.SharedKeys.v10301, maskMove101), (EN.Certificate.SharedKeys.v11177, maskMove11), (EN.Certificate.SharedKeys.v13492, maskMove98), (EN.Certificate.SharedKeys.v13940, maskMove12), (EN.Certificate.SharedKeys.v10306, maskMove21), (EN.Certificate.SharedKeys.v13497, maskMove13), (EN.Certificate.SharedKeys.v11181, maskMove22), (EN.Certificate.SharedKeys.v13944, maskMove14), (EN.Certificate.SharedKeys.v14682, maskMove95), (EN.Certificate.SharedKeys.v14838, maskMove15), (EN.Certificate.SharedKeys.v14841, maskMove24), (EN.Certificate.SharedKeys.v15085, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-758669) 33554432, #[(⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02668, maskMove0), (EN.Certificate.SharedKeys.v06244, maskMove25), (EN.Certificate.SharedKeys.v07796, maskMove3), (EN.Certificate.SharedKeys.v09655, maskMove26), (EN.Certificate.SharedKeys.v10546, maskMove4), (EN.Certificate.SharedKeys.v12558, maskMove27), (EN.Certificate.SharedKeys.v12897, maskMove7), (EN.Certificate.SharedKeys.v12898, maskMove28), (EN.Certificate.SharedKeys.v13738, maskMove8), (EN.Certificate.SharedKeys.v10301, maskMove101), (EN.Certificate.SharedKeys.v11177, maskMove11), (EN.Certificate.SharedKeys.v13492, maskMove98), (EN.Certificate.SharedKeys.v13940, maskMove12), (EN.Certificate.SharedKeys.v14682, maskMove95), (EN.Certificate.SharedKeys.v14838, maskMove15), (EN.Certificate.SharedKeys.v14841, maskMove24), (EN.Certificate.SharedKeys.v15085, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-4431721) 67108864, #[(⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06248, maskMove29), (EN.Certificate.SharedKeys.v16555, maskMove30), (EN.Certificate.SharedKeys.v17326, maskMove31), (EN.Certificate.SharedKeys.v18641, maskMove32), (EN.Certificate.SharedKeys.v19612, maskMove33), (EN.Certificate.SharedKeys.v18714, maskMove34), (EN.Certificate.SharedKeys.v19733, maskMove35), (EN.Certificate.SharedKeys.v22961, maskMove36), (EN.Certificate.SharedKeys.v23335, maskMove37), (EN.Certificate.SharedKeys.v22193, maskMove38), (EN.Certificate.SharedKeys.v24329, maskMove39), (EN.Certificate.SharedKeys.v25872, maskMove40), (EN.Certificate.SharedKeys.v26845, maskMove41), (EN.Certificate.SharedKeys.v26295, maskMove42), (EN.Certificate.SharedKeys.v27069, maskMove43), (EN.Certificate.SharedKeys.v30538, maskMove44), (EN.Certificate.SharedKeys.v31038, maskMove45), (EN.Certificate.SharedKeys.v25168, maskMove46), (EN.Certificate.SharedKeys.v25377, maskMove47), (EN.Certificate.SharedKeys.v28327, maskMove48), (EN.Certificate.SharedKeys.v29019, maskMove49), (EN.Certificate.SharedKeys.v28548, maskMove50), (EN.Certificate.SharedKeys.v29220, maskMove51), (EN.Certificate.SharedKeys.v31426, maskMove52), (EN.Certificate.SharedKeys.v31790, maskMove53), (EN.Certificate.SharedKeys.v32172, maskMove54), (EN.Certificate.SharedKeys.v32661, maskMove55), (EN.Certificate.SharedKeys.v33135, maskMove56), (EN.Certificate.SharedKeys.v33282, maskMove57), (EN.Certificate.SharedKeys.v33351, maskMove58), (EN.Certificate.SharedKeys.v33495, maskMove59), (EN.Certificate.SharedKeys.v33639, maskMove60), (EN.Certificate.SharedKeys.v33808, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3500413) 33554432, #[(⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06247, maskMove29), (EN.Certificate.SharedKeys.v16950, maskMove62), (EN.Certificate.SharedKeys.v17326, maskMove31), (EN.Certificate.SharedKeys.v19440, maskMove63), (EN.Certificate.SharedKeys.v19612, maskMove33), (EN.Certificate.SharedKeys.v19511, maskMove64), (EN.Certificate.SharedKeys.v19733, maskMove35), (EN.Certificate.SharedKeys.v23246, maskMove65), (EN.Certificate.SharedKeys.v23335, maskMove37), (EN.Certificate.SharedKeys.v24216, maskMove66), (EN.Certificate.SharedKeys.v24329, maskMove39), (EN.Certificate.SharedKeys.v26602, maskMove67), (EN.Certificate.SharedKeys.v26845, maskMove41), (EN.Certificate.SharedKeys.v26989, maskMove68), (EN.Certificate.SharedKeys.v27069, maskMove43), (EN.Certificate.SharedKeys.v30981, maskMove69), (EN.Certificate.SharedKeys.v31038, maskMove45), (EN.Certificate.SharedKeys.v24911, maskMove70), (EN.Certificate.SharedKeys.v25377, maskMove47), (EN.Certificate.SharedKeys.v27841, maskMove71), (EN.Certificate.SharedKeys.v29019, maskMove49), (EN.Certificate.SharedKeys.v29088, maskMove72), (EN.Certificate.SharedKeys.v29220, maskMove51), (EN.Certificate.SharedKeys.v31736, maskMove73), (EN.Certificate.SharedKeys.v31790, maskMove53), (EN.Certificate.SharedKeys.v32595, maskMove74), (EN.Certificate.SharedKeys.v32661, maskMove55), (EN.Certificate.SharedKeys.v33204, maskMove75), (EN.Certificate.SharedKeys.v33282, maskMove57), (EN.Certificate.SharedKeys.v33417, maskMove76), (EN.Certificate.SharedKeys.v33495, maskMove59), (EN.Certificate.SharedKeys.v33717, maskMove77), (EN.Certificate.SharedKeys.v33808, maskMove61)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07088
end
