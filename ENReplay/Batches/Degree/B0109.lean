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
namespace EN.Certificate.ReplayDegreeRows.Rows06976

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
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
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
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (354797) 33554432, #[(⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06167, maskMove0), (EN.Certificate.SharedKeys.v16751, maskMove1), (EN.Certificate.SharedKeys.v17313, maskMove2), (EN.Certificate.SharedKeys.v19422, maskMove3), (EN.Certificate.SharedKeys.v19584, maskMove4), (EN.Certificate.SharedKeys.v19426, maskMove5), (EN.Certificate.SharedKeys.v19595, maskMove6), (EN.Certificate.SharedKeys.v23232, maskMove7), (EN.Certificate.SharedKeys.v23315, maskMove8), (EN.Certificate.SharedKeys.v24201, maskMove9), (EN.Certificate.SharedKeys.v24313, maskMove10), (EN.Certificate.SharedKeys.v26569, maskMove11), (EN.Certificate.SharedKeys.v26811, maskMove12), (EN.Certificate.SharedKeys.v26587, maskMove13), (EN.Certificate.SharedKeys.v26829, maskMove14), (EN.Certificate.SharedKeys.v30921, maskMove15), (EN.Certificate.SharedKeys.v30964, maskMove16), (EN.Certificate.SharedKeys.v24570, maskMove17), (EN.Certificate.SharedKeys.v25201, maskMove18), (EN.Certificate.SharedKeys.v27565, maskMove19), (EN.Certificate.SharedKeys.v28378, maskMove20), (EN.Certificate.SharedKeys.v27582, maskMove21), (EN.Certificate.SharedKeys.v28397, maskMove22), (EN.Certificate.SharedKeys.v31680, maskMove23), (EN.Certificate.SharedKeys.v31720, maskMove24), (EN.Certificate.SharedKeys.v32545, maskMove25), (EN.Certificate.SharedKeys.v32580, maskMove26), (EN.Certificate.SharedKeys.v32764, maskMove27), (EN.Certificate.SharedKeys.v32842, maskMove28), (EN.Certificate.SharedKeys.v32768, maskMove29), (EN.Certificate.SharedKeys.v32846, maskMove30), (EN.Certificate.SharedKeys.v33009, maskMove31), (EN.Certificate.SharedKeys.v33078, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (2272361) 67108864, #[(⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06166, maskMove0), (EN.Certificate.SharedKeys.v18386, maskMove33), (EN.Certificate.SharedKeys.v18663, maskMove34), (EN.Certificate.SharedKeys.v19422, maskMove3), (EN.Certificate.SharedKeys.v19584, maskMove4), (EN.Certificate.SharedKeys.v22696, maskMove35), (EN.Certificate.SharedKeys.v22942, maskMove36), (EN.Certificate.SharedKeys.v23232, maskMove7), (EN.Certificate.SharedKeys.v23315, maskMove8), (EN.Certificate.SharedKeys.v25762, maskMove37), (EN.Certificate.SharedKeys.v25899, maskMove38), (EN.Certificate.SharedKeys.v26569, maskMove11), (EN.Certificate.SharedKeys.v26811, maskMove12), (EN.Certificate.SharedKeys.v30438, maskMove39), (EN.Certificate.SharedKeys.v30474, maskMove40), (EN.Certificate.SharedKeys.v30921, maskMove15), (EN.Certificate.SharedKeys.v30964, maskMove16), (EN.Certificate.SharedKeys.v27419, maskMove41), (EN.Certificate.SharedKeys.v28287, maskMove42), (EN.Certificate.SharedKeys.v27565, maskMove19), (EN.Certificate.SharedKeys.v28378, maskMove20), (EN.Certificate.SharedKeys.v31331, maskMove43), (EN.Certificate.SharedKeys.v31365, maskMove44), (EN.Certificate.SharedKeys.v31680, maskMove23), (EN.Certificate.SharedKeys.v31720, maskMove24), (EN.Certificate.SharedKeys.v32632, maskMove45), (EN.Certificate.SharedKeys.v32698, maskMove46), (EN.Certificate.SharedKeys.v32764, maskMove27), (EN.Certificate.SharedKeys.v32842, maskMove28), (EN.Certificate.SharedKeys.v32893, maskMove47), (EN.Certificate.SharedKeys.v32951, maskMove48), (EN.Certificate.SharedKeys.v33009, maskMove31), (EN.Certificate.SharedKeys.v33078, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-283955) 67108864, #[(⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06165, maskMove0), (EN.Certificate.SharedKeys.v18404, maskMove49), (EN.Certificate.SharedKeys.v18668, maskMove50), (EN.Certificate.SharedKeys.v19426, maskMove5), (EN.Certificate.SharedKeys.v19595, maskMove6), (EN.Certificate.SharedKeys.v22696, maskMove35), (EN.Certificate.SharedKeys.v22942, maskMove36), (EN.Certificate.SharedKeys.v23232, maskMove7), (EN.Certificate.SharedKeys.v23315, maskMove8), (EN.Certificate.SharedKeys.v25780, maskMove51), (EN.Certificate.SharedKeys.v25910, maskMove52), (EN.Certificate.SharedKeys.v26587, maskMove13), (EN.Certificate.SharedKeys.v26829, maskMove14), (EN.Certificate.SharedKeys.v30438, maskMove39), (EN.Certificate.SharedKeys.v30474, maskMove40), (EN.Certificate.SharedKeys.v30921, maskMove15), (EN.Certificate.SharedKeys.v30964, maskMove16), (EN.Certificate.SharedKeys.v27428, maskMove53), (EN.Certificate.SharedKeys.v28296, maskMove54), (EN.Certificate.SharedKeys.v27582, maskMove21), (EN.Certificate.SharedKeys.v28397, maskMove22), (EN.Certificate.SharedKeys.v31331, maskMove43), (EN.Certificate.SharedKeys.v31365, maskMove44), (EN.Certificate.SharedKeys.v31680, maskMove23), (EN.Certificate.SharedKeys.v31720, maskMove24), (EN.Certificate.SharedKeys.v32636, maskMove55), (EN.Certificate.SharedKeys.v32702, maskMove56), (EN.Certificate.SharedKeys.v32768, maskMove29), (EN.Certificate.SharedKeys.v32846, maskMove30), (EN.Certificate.SharedKeys.v32893, maskMove47), (EN.Certificate.SharedKeys.v32951, maskMove48), (EN.Certificate.SharedKeys.v33009, maskMove31), (EN.Certificate.SharedKeys.v33078, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-279605) 4194304, #[(⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06164, maskMove0), (EN.Certificate.SharedKeys.v21781, maskMove57), (EN.Certificate.SharedKeys.v22141, maskMove58), (EN.Certificate.SharedKeys.v24201, maskMove9), (EN.Certificate.SharedKeys.v24313, maskMove10), (EN.Certificate.SharedKeys.v25762, maskMove37), (EN.Certificate.SharedKeys.v25899, maskMove38), (EN.Certificate.SharedKeys.v26569, maskMove11), (EN.Certificate.SharedKeys.v26811, maskMove12), (EN.Certificate.SharedKeys.v25780, maskMove51), (EN.Certificate.SharedKeys.v25910, maskMove52), (EN.Certificate.SharedKeys.v26587, maskMove13), (EN.Certificate.SharedKeys.v26829, maskMove14), (EN.Certificate.SharedKeys.v30438, maskMove39), (EN.Certificate.SharedKeys.v30474, maskMove40), (EN.Certificate.SharedKeys.v30921, maskMove15), (EN.Certificate.SharedKeys.v30964, maskMove16), (EN.Certificate.SharedKeys.v32078, maskMove59), (EN.Certificate.SharedKeys.v32121, maskMove60), (EN.Certificate.SharedKeys.v32545, maskMove25), (EN.Certificate.SharedKeys.v32580, maskMove26), (EN.Certificate.SharedKeys.v32632, maskMove45), (EN.Certificate.SharedKeys.v32698, maskMove46), (EN.Certificate.SharedKeys.v32764, maskMove27), (EN.Certificate.SharedKeys.v32842, maskMove28), (EN.Certificate.SharedKeys.v32636, maskMove55), (EN.Certificate.SharedKeys.v32702, maskMove56), (EN.Certificate.SharedKeys.v32768, maskMove29), (EN.Certificate.SharedKeys.v32846, maskMove30), (EN.Certificate.SharedKeys.v32893, maskMove47), (EN.Certificate.SharedKeys.v32951, maskMove48), (EN.Certificate.SharedKeys.v33009, maskMove31), (EN.Certificate.SharedKeys.v33078, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-343181) 16777216, #[(⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06163, maskMove0), (EN.Certificate.SharedKeys.v24164, maskMove61), (EN.Certificate.SharedKeys.v25142, maskMove62), (EN.Certificate.SharedKeys.v24570, maskMove17), (EN.Certificate.SharedKeys.v25201, maskMove18), (EN.Certificate.SharedKeys.v27419, maskMove41), (EN.Certificate.SharedKeys.v28287, maskMove42), (EN.Certificate.SharedKeys.v27565, maskMove19), (EN.Certificate.SharedKeys.v28378, maskMove20), (EN.Certificate.SharedKeys.v27428, maskMove53), (EN.Certificate.SharedKeys.v28296, maskMove54), (EN.Certificate.SharedKeys.v27582, maskMove21), (EN.Certificate.SharedKeys.v28397, maskMove22), (EN.Certificate.SharedKeys.v31331, maskMove43), (EN.Certificate.SharedKeys.v31365, maskMove44), (EN.Certificate.SharedKeys.v31680, maskMove23), (EN.Certificate.SharedKeys.v31720, maskMove24), (EN.Certificate.SharedKeys.v32078, maskMove59), (EN.Certificate.SharedKeys.v32121, maskMove60), (EN.Certificate.SharedKeys.v32545, maskMove25), (EN.Certificate.SharedKeys.v32580, maskMove26), (EN.Certificate.SharedKeys.v32632, maskMove45), (EN.Certificate.SharedKeys.v32698, maskMove46), (EN.Certificate.SharedKeys.v32764, maskMove27), (EN.Certificate.SharedKeys.v32842, maskMove28), (EN.Certificate.SharedKeys.v32636, maskMove55), (EN.Certificate.SharedKeys.v32702, maskMove56), (EN.Certificate.SharedKeys.v32768, maskMove29), (EN.Certificate.SharedKeys.v32846, maskMove30), (EN.Certificate.SharedKeys.v32893, maskMove47), (EN.Certificate.SharedKeys.v32951, maskMove48), (EN.Certificate.SharedKeys.v33009, maskMove31), (EN.Certificate.SharedKeys.v33078, maskMove32)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2900637) 33554432, #[(⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 761, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02454, maskMove63), (EN.Certificate.SharedKeys.v06174, maskMove64), (EN.Certificate.SharedKeys.v07334, maskMove65), (EN.Certificate.SharedKeys.v09635, maskMove66), (EN.Certificate.SharedKeys.v10081, maskMove67), (EN.Certificate.SharedKeys.v12351, maskMove68), (EN.Certificate.SharedKeys.v12458, maskMove69), (EN.Certificate.SharedKeys.v12845, maskMove70), (EN.Certificate.SharedKeys.v13160, maskMove71), (EN.Certificate.SharedKeys.v09635, maskMove72), (EN.Certificate.SharedKeys.v10081, maskMove73), (EN.Certificate.SharedKeys.v12885, maskMove74), (EN.Certificate.SharedKeys.v13244, maskMove75), (EN.Certificate.SharedKeys.v12845, maskMove76), (EN.Certificate.SharedKeys.v13160, maskMove77), (EN.Certificate.SharedKeys.v14504, maskMove78), (EN.Certificate.SharedKeys.v14565, maskMove79)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1354743) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02459, maskMove63), (EN.Certificate.SharedKeys.v04866, maskMove80), (EN.Certificate.SharedKeys.v07311, maskMove81), (EN.Certificate.SharedKeys.v07332, maskMove82), (EN.Certificate.SharedKeys.v10079, maskMove83), (EN.Certificate.SharedKeys.v07334, maskMove65), (EN.Certificate.SharedKeys.v10081, maskMove67), (EN.Certificate.SharedKeys.v12458, maskMove69), (EN.Certificate.SharedKeys.v13160, maskMove71), (EN.Certificate.SharedKeys.v07311, maskMove84), (EN.Certificate.SharedKeys.v12477, maskMove85), (EN.Certificate.SharedKeys.v10079, maskMove86), (EN.Certificate.SharedKeys.v13241, maskMove87), (EN.Certificate.SharedKeys.v10081, maskMove73), (EN.Certificate.SharedKeys.v13244, maskMove75), (EN.Certificate.SharedKeys.v13160, maskMove77), (EN.Certificate.SharedKeys.v14565, maskMove79)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-144639) 33554432, #[(⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02453, maskMove88), (EN.Certificate.SharedKeys.v06097, maskMove89), (EN.Certificate.SharedKeys.v07311, maskMove81), (EN.Certificate.SharedKeys.v09633, maskMove90), (EN.Certificate.SharedKeys.v10079, maskMove83), (EN.Certificate.SharedKeys.v09635, maskMove66), (EN.Certificate.SharedKeys.v10081, maskMove67), (EN.Certificate.SharedKeys.v12845, maskMove70), (EN.Certificate.SharedKeys.v13160, maskMove71), (EN.Certificate.SharedKeys.v12379, maskMove91), (EN.Certificate.SharedKeys.v12477, maskMove85), (EN.Certificate.SharedKeys.v12882, maskMove92), (EN.Certificate.SharedKeys.v13241, maskMove87), (EN.Certificate.SharedKeys.v12885, maskMove74), (EN.Certificate.SharedKeys.v13244, maskMove75), (EN.Certificate.SharedKeys.v14504, maskMove78), (EN.Certificate.SharedKeys.v14565, maskMove79)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-144639) 33554432, #[(⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-5769323) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02455, maskMove63), (EN.Certificate.SharedKeys.v06171, maskMove93), (EN.Certificate.SharedKeys.v07332, maskMove82), (EN.Certificate.SharedKeys.v09633, maskMove90), (EN.Certificate.SharedKeys.v10079, maskMove83), (EN.Certificate.SharedKeys.v12351, maskMove68), (EN.Certificate.SharedKeys.v12458, maskMove69), (EN.Certificate.SharedKeys.v12845, maskMove70), (EN.Certificate.SharedKeys.v13160, maskMove71), (EN.Certificate.SharedKeys.v09633, maskMove94), (EN.Certificate.SharedKeys.v10079, maskMove86), (EN.Certificate.SharedKeys.v12882, maskMove92), (EN.Certificate.SharedKeys.v13241, maskMove87), (EN.Certificate.SharedKeys.v12845, maskMove76), (EN.Certificate.SharedKeys.v13160, maskMove77), (EN.Certificate.SharedKeys.v14504, maskMove78), (EN.Certificate.SharedKeys.v14565, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-8561021) 67108864, #[(⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06174, maskMove0), (EN.Certificate.SharedKeys.v16544, maskMove95), (EN.Certificate.SharedKeys.v17314, maskMove2), (EN.Certificate.SharedKeys.v18664, maskMove34), (EN.Certificate.SharedKeys.v19586, maskMove4), (EN.Certificate.SharedKeys.v18664, maskMove50), (EN.Certificate.SharedKeys.v19586, maskMove6), (EN.Certificate.SharedKeys.v22943, maskMove36), (EN.Certificate.SharedKeys.v23316, maskMove8), (EN.Certificate.SharedKeys.v22142, maskMove58), (EN.Certificate.SharedKeys.v24315, maskMove10), (EN.Certificate.SharedKeys.v25901, maskMove38), (EN.Certificate.SharedKeys.v26814, maskMove12), (EN.Certificate.SharedKeys.v25901, maskMove52), (EN.Certificate.SharedKeys.v26814, maskMove14), (EN.Certificate.SharedKeys.v30475, maskMove40), (EN.Certificate.SharedKeys.v30965, maskMove16), (EN.Certificate.SharedKeys.v25143, maskMove62), (EN.Certificate.SharedKeys.v25203, maskMove18), (EN.Certificate.SharedKeys.v28288, maskMove42), (EN.Certificate.SharedKeys.v28380, maskMove20), (EN.Certificate.SharedKeys.v28288, maskMove54), (EN.Certificate.SharedKeys.v28380, maskMove22), (EN.Certificate.SharedKeys.v31366, maskMove44), (EN.Certificate.SharedKeys.v31721, maskMove24), (EN.Certificate.SharedKeys.v32122, maskMove60), (EN.Certificate.SharedKeys.v32581, maskMove26), (EN.Certificate.SharedKeys.v32699, maskMove46), (EN.Certificate.SharedKeys.v32843, maskMove28), (EN.Certificate.SharedKeys.v32699, maskMove56), (EN.Certificate.SharedKeys.v32843, maskMove30), (EN.Certificate.SharedKeys.v32952, maskMove48), (EN.Certificate.SharedKeys.v33079, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (879827) 16777216, #[(⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06173, maskMove0), (EN.Certificate.SharedKeys.v16752, maskMove1), (EN.Certificate.SharedKeys.v17314, maskMove2), (EN.Certificate.SharedKeys.v19423, maskMove3), (EN.Certificate.SharedKeys.v19586, maskMove4), (EN.Certificate.SharedKeys.v19423, maskMove5), (EN.Certificate.SharedKeys.v19586, maskMove6), (EN.Certificate.SharedKeys.v23233, maskMove7), (EN.Certificate.SharedKeys.v23316, maskMove8), (EN.Certificate.SharedKeys.v24202, maskMove9), (EN.Certificate.SharedKeys.v24315, maskMove10), (EN.Certificate.SharedKeys.v26572, maskMove11), (EN.Certificate.SharedKeys.v26814, maskMove12), (EN.Certificate.SharedKeys.v26572, maskMove13), (EN.Certificate.SharedKeys.v26814, maskMove14), (EN.Certificate.SharedKeys.v30922, maskMove15), (EN.Certificate.SharedKeys.v30965, maskMove16), (EN.Certificate.SharedKeys.v24571, maskMove17), (EN.Certificate.SharedKeys.v25203, maskMove18), (EN.Certificate.SharedKeys.v27567, maskMove19), (EN.Certificate.SharedKeys.v28380, maskMove20), (EN.Certificate.SharedKeys.v27567, maskMove21), (EN.Certificate.SharedKeys.v28380, maskMove22), (EN.Certificate.SharedKeys.v31681, maskMove23), (EN.Certificate.SharedKeys.v31721, maskMove24), (EN.Certificate.SharedKeys.v32546, maskMove25), (EN.Certificate.SharedKeys.v32581, maskMove26), (EN.Certificate.SharedKeys.v32765, maskMove27), (EN.Certificate.SharedKeys.v32843, maskMove28), (EN.Certificate.SharedKeys.v32765, maskMove29), (EN.Certificate.SharedKeys.v32843, maskMove30), (EN.Certificate.SharedKeys.v33010, maskMove31), (EN.Certificate.SharedKeys.v33079, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-491907) 67108864, #[(⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06172, maskMove96), (EN.Certificate.SharedKeys.v18393, maskMove33), (EN.Certificate.SharedKeys.v18664, maskMove34), (EN.Certificate.SharedKeys.v19423, maskMove3), (EN.Certificate.SharedKeys.v19586, maskMove4), (EN.Certificate.SharedKeys.v22697, maskMove35), (EN.Certificate.SharedKeys.v22943, maskMove36), (EN.Certificate.SharedKeys.v23233, maskMove7), (EN.Certificate.SharedKeys.v23316, maskMove8), (EN.Certificate.SharedKeys.v25766, maskMove37), (EN.Certificate.SharedKeys.v25901, maskMove38), (EN.Certificate.SharedKeys.v26572, maskMove11), (EN.Certificate.SharedKeys.v26814, maskMove12), (EN.Certificate.SharedKeys.v30439, maskMove39), (EN.Certificate.SharedKeys.v30475, maskMove40), (EN.Certificate.SharedKeys.v30922, maskMove15), (EN.Certificate.SharedKeys.v30965, maskMove16), (EN.Certificate.SharedKeys.v27422, maskMove41), (EN.Certificate.SharedKeys.v28288, maskMove42), (EN.Certificate.SharedKeys.v27567, maskMove19), (EN.Certificate.SharedKeys.v28380, maskMove20), (EN.Certificate.SharedKeys.v31332, maskMove43), (EN.Certificate.SharedKeys.v31366, maskMove44), (EN.Certificate.SharedKeys.v31681, maskMove23), (EN.Certificate.SharedKeys.v31721, maskMove24), (EN.Certificate.SharedKeys.v32633, maskMove45), (EN.Certificate.SharedKeys.v32699, maskMove46), (EN.Certificate.SharedKeys.v32765, maskMove27), (EN.Certificate.SharedKeys.v32843, maskMove28), (EN.Certificate.SharedKeys.v32894, maskMove47), (EN.Certificate.SharedKeys.v32952, maskMove48), (EN.Certificate.SharedKeys.v33010, maskMove31), (EN.Certificate.SharedKeys.v33079, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-491907) 67108864, #[(⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1703707) 33554432, #[(⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06171, maskMove0), (EN.Certificate.SharedKeys.v21782, maskMove57), (EN.Certificate.SharedKeys.v22142, maskMove58), (EN.Certificate.SharedKeys.v24202, maskMove9), (EN.Certificate.SharedKeys.v24315, maskMove10), (EN.Certificate.SharedKeys.v25766, maskMove37), (EN.Certificate.SharedKeys.v25901, maskMove38), (EN.Certificate.SharedKeys.v26572, maskMove11), (EN.Certificate.SharedKeys.v26814, maskMove12), (EN.Certificate.SharedKeys.v25766, maskMove51), (EN.Certificate.SharedKeys.v25901, maskMove52), (EN.Certificate.SharedKeys.v26572, maskMove13), (EN.Certificate.SharedKeys.v26814, maskMove14), (EN.Certificate.SharedKeys.v30439, maskMove39), (EN.Certificate.SharedKeys.v30475, maskMove40), (EN.Certificate.SharedKeys.v30922, maskMove15), (EN.Certificate.SharedKeys.v30965, maskMove16), (EN.Certificate.SharedKeys.v32079, maskMove59), (EN.Certificate.SharedKeys.v32122, maskMove60), (EN.Certificate.SharedKeys.v32546, maskMove25), (EN.Certificate.SharedKeys.v32581, maskMove26), (EN.Certificate.SharedKeys.v32633, maskMove45), (EN.Certificate.SharedKeys.v32699, maskMove46), (EN.Certificate.SharedKeys.v32765, maskMove27), (EN.Certificate.SharedKeys.v32843, maskMove28), (EN.Certificate.SharedKeys.v32633, maskMove55), (EN.Certificate.SharedKeys.v32699, maskMove56), (EN.Certificate.SharedKeys.v32765, maskMove29), (EN.Certificate.SharedKeys.v32843, maskMove30), (EN.Certificate.SharedKeys.v32894, maskMove47), (EN.Certificate.SharedKeys.v32952, maskMove48), (EN.Certificate.SharedKeys.v33010, maskMove31), (EN.Certificate.SharedKeys.v33079, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1226495) 67108864, #[(⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06170, maskMove0), (EN.Certificate.SharedKeys.v24165, maskMove61), (EN.Certificate.SharedKeys.v25143, maskMove62), (EN.Certificate.SharedKeys.v24571, maskMove17), (EN.Certificate.SharedKeys.v25203, maskMove18), (EN.Certificate.SharedKeys.v27422, maskMove41), (EN.Certificate.SharedKeys.v28288, maskMove42), (EN.Certificate.SharedKeys.v27567, maskMove19), (EN.Certificate.SharedKeys.v28380, maskMove20), (EN.Certificate.SharedKeys.v27422, maskMove97), (EN.Certificate.SharedKeys.v28288, maskMove54), (EN.Certificate.SharedKeys.v27567, maskMove21), (EN.Certificate.SharedKeys.v28380, maskMove22), (EN.Certificate.SharedKeys.v31332, maskMove43), (EN.Certificate.SharedKeys.v31366, maskMove44), (EN.Certificate.SharedKeys.v31681, maskMove23), (EN.Certificate.SharedKeys.v31721, maskMove24), (EN.Certificate.SharedKeys.v32079, maskMove59), (EN.Certificate.SharedKeys.v32122, maskMove60), (EN.Certificate.SharedKeys.v32546, maskMove25), (EN.Certificate.SharedKeys.v32581, maskMove26), (EN.Certificate.SharedKeys.v32633, maskMove45), (EN.Certificate.SharedKeys.v32699, maskMove46), (EN.Certificate.SharedKeys.v32765, maskMove27), (EN.Certificate.SharedKeys.v32843, maskMove28), (EN.Certificate.SharedKeys.v32633, maskMove55), (EN.Certificate.SharedKeys.v32699, maskMove56), (EN.Certificate.SharedKeys.v32765, maskMove29), (EN.Certificate.SharedKeys.v32843, maskMove30), (EN.Certificate.SharedKeys.v32894, maskMove47), (EN.Certificate.SharedKeys.v32952, maskMove48), (EN.Certificate.SharedKeys.v33010, maskMove31), (EN.Certificate.SharedKeys.v33079, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows06976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06992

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
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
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
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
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
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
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
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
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
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  source := 526809
  destination := 39523
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-668761) 33554432, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02438, maskMove0), (EN.Certificate.SharedKeys.v06181, maskMove1), (EN.Certificate.SharedKeys.v07341, maskMove2), (EN.Certificate.SharedKeys.v12344, maskMove3), (EN.Certificate.SharedKeys.v12452, maskMove4), (EN.Certificate.SharedKeys.v09628, maskMove5), (EN.Certificate.SharedKeys.v10074, maskMove6), (EN.Certificate.SharedKeys.v12838, maskMove7), (EN.Certificate.SharedKeys.v13153, maskMove8), (EN.Certificate.SharedKeys.v09676, maskMove9), (EN.Certificate.SharedKeys.v10148, maskMove10), (EN.Certificate.SharedKeys.v12889, maskMove11), (EN.Certificate.SharedKeys.v13248, maskMove12), (EN.Certificate.SharedKeys.v12892, maskMove13), (EN.Certificate.SharedKeys.v13251, maskMove14), (EN.Certificate.SharedKeys.v14498, maskMove15), (EN.Certificate.SharedKeys.v14559, maskMove16)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1757999) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02446, maskMove0), (EN.Certificate.SharedKeys.v04860, maskMove17), (EN.Certificate.SharedKeys.v07303, maskMove18), (EN.Certificate.SharedKeys.v07304, maskMove19), (EN.Certificate.SharedKeys.v10059, maskMove20), (EN.Certificate.SharedKeys.v07339, maskMove21), (EN.Certificate.SharedKeys.v10071, maskMove22), (EN.Certificate.SharedKeys.v12451, maskMove23), (EN.Certificate.SharedKeys.v13152, maskMove24), (EN.Certificate.SharedKeys.v07341, maskMove2), (EN.Certificate.SharedKeys.v12452, maskMove4), (EN.Certificate.SharedKeys.v10074, maskMove6), (EN.Certificate.SharedKeys.v13153, maskMove8), (EN.Certificate.SharedKeys.v10148, maskMove10), (EN.Certificate.SharedKeys.v13248, maskMove12), (EN.Certificate.SharedKeys.v13251, maskMove14), (EN.Certificate.SharedKeys.v14559, maskMove16)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2745259) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02441, maskMove0), (EN.Certificate.SharedKeys.v06090, maskMove25), (EN.Certificate.SharedKeys.v07304, maskMove19), (EN.Certificate.SharedKeys.v09620, maskMove26), (EN.Certificate.SharedKeys.v10059, maskMove20), (EN.Certificate.SharedKeys.v12342, maskMove27), (EN.Certificate.SharedKeys.v12451, maskMove23), (EN.Certificate.SharedKeys.v12837, maskMove28), (EN.Certificate.SharedKeys.v13152, maskMove24), (EN.Certificate.SharedKeys.v09628, maskMove5), (EN.Certificate.SharedKeys.v10074, maskMove6), (EN.Certificate.SharedKeys.v12838, maskMove7), (EN.Certificate.SharedKeys.v13153, maskMove8), (EN.Certificate.SharedKeys.v12892, maskMove13), (EN.Certificate.SharedKeys.v13251, maskMove14), (EN.Certificate.SharedKeys.v14498, maskMove15), (EN.Certificate.SharedKeys.v14559, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-66485) 4194304, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02439, maskMove0), (EN.Certificate.SharedKeys.v06178, maskMove29), (EN.Certificate.SharedKeys.v07339, maskMove21), (EN.Certificate.SharedKeys.v09625, maskMove30), (EN.Certificate.SharedKeys.v10071, maskMove22), (EN.Certificate.SharedKeys.v12342, maskMove27), (EN.Certificate.SharedKeys.v12451, maskMove23), (EN.Certificate.SharedKeys.v12837, maskMove28), (EN.Certificate.SharedKeys.v13152, maskMove24), (EN.Certificate.SharedKeys.v09676, maskMove9), (EN.Certificate.SharedKeys.v10148, maskMove10), (EN.Certificate.SharedKeys.v12889, maskMove11), (EN.Certificate.SharedKeys.v13248, maskMove12), (EN.Certificate.SharedKeys.v12892, maskMove13), (EN.Certificate.SharedKeys.v13251, maskMove14), (EN.Certificate.SharedKeys.v14498, maskMove15), (EN.Certificate.SharedKeys.v14559, maskMove16)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-240759) 33554432, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02442, maskMove31), (EN.Certificate.SharedKeys.v06089, maskMove32), (EN.Certificate.SharedKeys.v07303, maskMove18), (EN.Certificate.SharedKeys.v09620, maskMove26), (EN.Certificate.SharedKeys.v10059, maskMove20), (EN.Certificate.SharedKeys.v09625, maskMove30), (EN.Certificate.SharedKeys.v10071, maskMove22), (EN.Certificate.SharedKeys.v12837, maskMove28), (EN.Certificate.SharedKeys.v13152, maskMove24), (EN.Certificate.SharedKeys.v12344, maskMove3), (EN.Certificate.SharedKeys.v12452, maskMove4), (EN.Certificate.SharedKeys.v12838, maskMove7), (EN.Certificate.SharedKeys.v13153, maskMove8), (EN.Certificate.SharedKeys.v12889, maskMove11), (EN.Certificate.SharedKeys.v13248, maskMove12), (EN.Certificate.SharedKeys.v14498, maskMove15), (EN.Certificate.SharedKeys.v14559, maskMove16)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1093693) 33554432, #[(⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06181, maskMove33), (EN.Certificate.SharedKeys.v16545, maskMove34), (EN.Certificate.SharedKeys.v17315, maskMove35), (EN.Certificate.SharedKeys.v18665, maskMove36), (EN.Certificate.SharedKeys.v19587, maskMove37), (EN.Certificate.SharedKeys.v18669, maskMove38), (EN.Certificate.SharedKeys.v19596, maskMove39), (EN.Certificate.SharedKeys.v22944, maskMove40), (EN.Certificate.SharedKeys.v23317, maskMove41), (EN.Certificate.SharedKeys.v22136, maskMove42), (EN.Certificate.SharedKeys.v24314, maskMove43), (EN.Certificate.SharedKeys.v25900, maskMove44), (EN.Certificate.SharedKeys.v26813, maskMove45), (EN.Certificate.SharedKeys.v25906, maskMove46), (EN.Certificate.SharedKeys.v26825, maskMove47), (EN.Certificate.SharedKeys.v30476, maskMove48), (EN.Certificate.SharedKeys.v30966, maskMove49), (EN.Certificate.SharedKeys.v25144, maskMove50), (EN.Certificate.SharedKeys.v25204, maskMove51), (EN.Certificate.SharedKeys.v28289, maskMove52), (EN.Certificate.SharedKeys.v28381, maskMove53), (EN.Certificate.SharedKeys.v28297, maskMove54), (EN.Certificate.SharedKeys.v28398, maskMove55), (EN.Certificate.SharedKeys.v31367, maskMove56), (EN.Certificate.SharedKeys.v31722, maskMove57), (EN.Certificate.SharedKeys.v32123, maskMove58), (EN.Certificate.SharedKeys.v32582, maskMove59), (EN.Certificate.SharedKeys.v32700, maskMove60), (EN.Certificate.SharedKeys.v32844, maskMove61), (EN.Certificate.SharedKeys.v32703, maskMove62), (EN.Certificate.SharedKeys.v32847, maskMove63), (EN.Certificate.SharedKeys.v32953, maskMove64), (EN.Certificate.SharedKeys.v33080, maskMove65)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (321261) 16777216, #[(⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06180, maskMove33), (EN.Certificate.SharedKeys.v16753, maskMove66), (EN.Certificate.SharedKeys.v17315, maskMove35), (EN.Certificate.SharedKeys.v19424, maskMove67), (EN.Certificate.SharedKeys.v19587, maskMove37), (EN.Certificate.SharedKeys.v19428, maskMove68), (EN.Certificate.SharedKeys.v19596, maskMove39), (EN.Certificate.SharedKeys.v23234, maskMove69), (EN.Certificate.SharedKeys.v23317, maskMove41), (EN.Certificate.SharedKeys.v24197, maskMove70), (EN.Certificate.SharedKeys.v24314, maskMove43), (EN.Certificate.SharedKeys.v26571, maskMove71), (EN.Certificate.SharedKeys.v26813, maskMove45), (EN.Certificate.SharedKeys.v26583, maskMove72), (EN.Certificate.SharedKeys.v26825, maskMove47), (EN.Certificate.SharedKeys.v30923, maskMove73), (EN.Certificate.SharedKeys.v30966, maskMove49), (EN.Certificate.SharedKeys.v24573, maskMove74), (EN.Certificate.SharedKeys.v25204, maskMove51), (EN.Certificate.SharedKeys.v27568, maskMove75), (EN.Certificate.SharedKeys.v28381, maskMove53), (EN.Certificate.SharedKeys.v27583, maskMove76), (EN.Certificate.SharedKeys.v28398, maskMove55), (EN.Certificate.SharedKeys.v31682, maskMove77), (EN.Certificate.SharedKeys.v31722, maskMove57), (EN.Certificate.SharedKeys.v32547, maskMove78), (EN.Certificate.SharedKeys.v32582, maskMove59), (EN.Certificate.SharedKeys.v32766, maskMove79), (EN.Certificate.SharedKeys.v32844, maskMove61), (EN.Certificate.SharedKeys.v32769, maskMove80), (EN.Certificate.SharedKeys.v32847, maskMove63), (EN.Certificate.SharedKeys.v33011, maskMove81), (EN.Certificate.SharedKeys.v33080, maskMove65)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-482065) 67108864, #[(⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06179, maskMove33), (EN.Certificate.SharedKeys.v18392, maskMove82), (EN.Certificate.SharedKeys.v18665, maskMove36), (EN.Certificate.SharedKeys.v19424, maskMove67), (EN.Certificate.SharedKeys.v19587, maskMove37), (EN.Certificate.SharedKeys.v22698, maskMove83), (EN.Certificate.SharedKeys.v22944, maskMove40), (EN.Certificate.SharedKeys.v23234, maskMove69), (EN.Certificate.SharedKeys.v23317, maskMove41), (EN.Certificate.SharedKeys.v25765, maskMove84), (EN.Certificate.SharedKeys.v25900, maskMove44), (EN.Certificate.SharedKeys.v26571, maskMove71), (EN.Certificate.SharedKeys.v26813, maskMove45), (EN.Certificate.SharedKeys.v30440, maskMove85), (EN.Certificate.SharedKeys.v30476, maskMove48), (EN.Certificate.SharedKeys.v30923, maskMove73), (EN.Certificate.SharedKeys.v30966, maskMove49), (EN.Certificate.SharedKeys.v27421, maskMove86), (EN.Certificate.SharedKeys.v28289, maskMove52), (EN.Certificate.SharedKeys.v27568, maskMove75), (EN.Certificate.SharedKeys.v28381, maskMove53), (EN.Certificate.SharedKeys.v31333, maskMove87), (EN.Certificate.SharedKeys.v31367, maskMove56), (EN.Certificate.SharedKeys.v31682, maskMove77), (EN.Certificate.SharedKeys.v31722, maskMove57), (EN.Certificate.SharedKeys.v32634, maskMove88), (EN.Certificate.SharedKeys.v32700, maskMove60), (EN.Certificate.SharedKeys.v32766, maskMove79), (EN.Certificate.SharedKeys.v32844, maskMove61), (EN.Certificate.SharedKeys.v32895, maskMove89), (EN.Certificate.SharedKeys.v32953, maskMove64), (EN.Certificate.SharedKeys.v33011, maskMove81), (EN.Certificate.SharedKeys.v33080, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (92087) 33554432, #[(⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06178, maskMove33), (EN.Certificate.SharedKeys.v18405, maskMove90), (EN.Certificate.SharedKeys.v18669, maskMove38), (EN.Certificate.SharedKeys.v19428, maskMove68), (EN.Certificate.SharedKeys.v19596, maskMove39), (EN.Certificate.SharedKeys.v22698, maskMove83), (EN.Certificate.SharedKeys.v22944, maskMove40), (EN.Certificate.SharedKeys.v23234, maskMove69), (EN.Certificate.SharedKeys.v23317, maskMove41), (EN.Certificate.SharedKeys.v25778, maskMove91), (EN.Certificate.SharedKeys.v25906, maskMove46), (EN.Certificate.SharedKeys.v26583, maskMove72), (EN.Certificate.SharedKeys.v26825, maskMove47), (EN.Certificate.SharedKeys.v30440, maskMove85), (EN.Certificate.SharedKeys.v30476, maskMove48), (EN.Certificate.SharedKeys.v30923, maskMove73), (EN.Certificate.SharedKeys.v30966, maskMove49), (EN.Certificate.SharedKeys.v27429, maskMove92), (EN.Certificate.SharedKeys.v28297, maskMove54), (EN.Certificate.SharedKeys.v27583, maskMove76), (EN.Certificate.SharedKeys.v28398, maskMove55), (EN.Certificate.SharedKeys.v31333, maskMove87), (EN.Certificate.SharedKeys.v31367, maskMove56), (EN.Certificate.SharedKeys.v31682, maskMove77), (EN.Certificate.SharedKeys.v31722, maskMove57), (EN.Certificate.SharedKeys.v32637, maskMove93), (EN.Certificate.SharedKeys.v32703, maskMove62), (EN.Certificate.SharedKeys.v32769, maskMove80), (EN.Certificate.SharedKeys.v32847, maskMove63), (EN.Certificate.SharedKeys.v32895, maskMove89), (EN.Certificate.SharedKeys.v32953, maskMove64), (EN.Certificate.SharedKeys.v33011, maskMove81), (EN.Certificate.SharedKeys.v33080, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-833057) 33554432, #[(⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06177, maskMove33), (EN.Certificate.SharedKeys.v21775, maskMove94), (EN.Certificate.SharedKeys.v22136, maskMove42), (EN.Certificate.SharedKeys.v24197, maskMove70), (EN.Certificate.SharedKeys.v24314, maskMove43), (EN.Certificate.SharedKeys.v25765, maskMove84), (EN.Certificate.SharedKeys.v25900, maskMove44), (EN.Certificate.SharedKeys.v26571, maskMove71), (EN.Certificate.SharedKeys.v26813, maskMove45), (EN.Certificate.SharedKeys.v25778, maskMove91), (EN.Certificate.SharedKeys.v25906, maskMove46), (EN.Certificate.SharedKeys.v26583, maskMove72), (EN.Certificate.SharedKeys.v26825, maskMove47), (EN.Certificate.SharedKeys.v30440, maskMove85), (EN.Certificate.SharedKeys.v30476, maskMove48), (EN.Certificate.SharedKeys.v30923, maskMove73), (EN.Certificate.SharedKeys.v30966, maskMove49), (EN.Certificate.SharedKeys.v32062, maskMove95), (EN.Certificate.SharedKeys.v32123, maskMove58), (EN.Certificate.SharedKeys.v32547, maskMove78), (EN.Certificate.SharedKeys.v32582, maskMove59), (EN.Certificate.SharedKeys.v32634, maskMove88), (EN.Certificate.SharedKeys.v32700, maskMove60), (EN.Certificate.SharedKeys.v32766, maskMove79), (EN.Certificate.SharedKeys.v32844, maskMove61), (EN.Certificate.SharedKeys.v32637, maskMove93), (EN.Certificate.SharedKeys.v32703, maskMove62), (EN.Certificate.SharedKeys.v32769, maskMove80), (EN.Certificate.SharedKeys.v32847, maskMove63), (EN.Certificate.SharedKeys.v32895, maskMove89), (EN.Certificate.SharedKeys.v32953, maskMove64), (EN.Certificate.SharedKeys.v33011, maskMove81), (EN.Certificate.SharedKeys.v33080, maskMove65)]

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
  replayPatternAt 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1535193) 67108864, #[(⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06176, maskMove33), (EN.Certificate.SharedKeys.v24166, maskMove96), (EN.Certificate.SharedKeys.v25144, maskMove50), (EN.Certificate.SharedKeys.v24573, maskMove74), (EN.Certificate.SharedKeys.v25204, maskMove51), (EN.Certificate.SharedKeys.v27421, maskMove86), (EN.Certificate.SharedKeys.v28289, maskMove52), (EN.Certificate.SharedKeys.v27568, maskMove75), (EN.Certificate.SharedKeys.v28381, maskMove53), (EN.Certificate.SharedKeys.v27429, maskMove92), (EN.Certificate.SharedKeys.v28297, maskMove54), (EN.Certificate.SharedKeys.v27583, maskMove76), (EN.Certificate.SharedKeys.v28398, maskMove55), (EN.Certificate.SharedKeys.v31333, maskMove87), (EN.Certificate.SharedKeys.v31367, maskMove56), (EN.Certificate.SharedKeys.v31682, maskMove77), (EN.Certificate.SharedKeys.v31722, maskMove57), (EN.Certificate.SharedKeys.v32062, maskMove95), (EN.Certificate.SharedKeys.v32123, maskMove58), (EN.Certificate.SharedKeys.v32547, maskMove78), (EN.Certificate.SharedKeys.v32582, maskMove59), (EN.Certificate.SharedKeys.v32634, maskMove88), (EN.Certificate.SharedKeys.v32700, maskMove60), (EN.Certificate.SharedKeys.v32766, maskMove79), (EN.Certificate.SharedKeys.v32844, maskMove61), (EN.Certificate.SharedKeys.v32637, maskMove93), (EN.Certificate.SharedKeys.v32703, maskMove62), (EN.Certificate.SharedKeys.v32769, maskMove80), (EN.Certificate.SharedKeys.v32847, maskMove63), (EN.Certificate.SharedKeys.v32895, maskMove89), (EN.Certificate.SharedKeys.v32953, maskMove64), (EN.Certificate.SharedKeys.v33011, maskMove81), (EN.Certificate.SharedKeys.v33080, maskMove65)]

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
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-80573) 4194304, #[(⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 761, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02466, maskMove0), (EN.Certificate.SharedKeys.v06188, maskMove29), (EN.Certificate.SharedKeys.v07354, maskMove21), (EN.Certificate.SharedKeys.v09649, maskMove30), (EN.Certificate.SharedKeys.v10095, maskMove22), (EN.Certificate.SharedKeys.v12356, maskMove27), (EN.Certificate.SharedKeys.v12462, maskMove97), (EN.Certificate.SharedKeys.v12857, maskMove28), (EN.Certificate.SharedKeys.v13172, maskMove24), (EN.Certificate.SharedKeys.v09704, maskMove9), (EN.Certificate.SharedKeys.v10176, maskMove10), (EN.Certificate.SharedKeys.v12927, maskMove11), (EN.Certificate.SharedKeys.v13286, maskMove12), (EN.Certificate.SharedKeys.v12943, maskMove13), (EN.Certificate.SharedKeys.v13302, maskMove14), (EN.Certificate.SharedKeys.v14522, maskMove15), (EN.Certificate.SharedKeys.v14583, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-796893) 33554432, #[(⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02474, maskMove0), (EN.Certificate.SharedKeys.v04877, maskMove17), (EN.Certificate.SharedKeys.v07317, maskMove98), (EN.Certificate.SharedKeys.v07351, maskMove99), (EN.Certificate.SharedKeys.v10093, maskMove20), (EN.Certificate.SharedKeys.v07354, maskMove21), (EN.Certificate.SharedKeys.v10095, maskMove22), (EN.Certificate.SharedKeys.v12462, maskMove97), (EN.Certificate.SharedKeys.v13172, maskMove24), (EN.Certificate.SharedKeys.v07370, maskMove2), (EN.Certificate.SharedKeys.v12487, maskMove100), (EN.Certificate.SharedKeys.v10172, maskMove6), (EN.Certificate.SharedKeys.v13282, maskMove8), (EN.Certificate.SharedKeys.v10176, maskMove10), (EN.Certificate.SharedKeys.v13286, maskMove12), (EN.Certificate.SharedKeys.v13302, maskMove14), (EN.Certificate.SharedKeys.v14583, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-492909) 33554432, #[(⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02470, maskMove0), (EN.Certificate.SharedKeys.v06078, maskMove32), (EN.Certificate.SharedKeys.v07317, maskMove98), (EN.Certificate.SharedKeys.v09647, maskMove26), (EN.Certificate.SharedKeys.v10093, maskMove20), (EN.Certificate.SharedKeys.v09649, maskMove30), (EN.Certificate.SharedKeys.v10095, maskMove22), (EN.Certificate.SharedKeys.v12857, maskMove28), (EN.Certificate.SharedKeys.v13172, maskMove24), (EN.Certificate.SharedKeys.v12390, maskMove3), (EN.Certificate.SharedKeys.v12487, maskMove100), (EN.Certificate.SharedKeys.v12923, maskMove7), (EN.Certificate.SharedKeys.v13282, maskMove8), (EN.Certificate.SharedKeys.v12927, maskMove11), (EN.Certificate.SharedKeys.v13286, maskMove12), (EN.Certificate.SharedKeys.v14522, maskMove15), (EN.Certificate.SharedKeys.v14583, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-942469) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02465, maskMove0), (EN.Certificate.SharedKeys.v06128, maskMove1), (EN.Certificate.SharedKeys.v07370, maskMove2), (EN.Certificate.SharedKeys.v12390, maskMove3), (EN.Certificate.SharedKeys.v12487, maskMove100), (EN.Certificate.SharedKeys.v09700, maskMove5), (EN.Certificate.SharedKeys.v10172, maskMove6), (EN.Certificate.SharedKeys.v12923, maskMove7), (EN.Certificate.SharedKeys.v13282, maskMove8), (EN.Certificate.SharedKeys.v09704, maskMove9), (EN.Certificate.SharedKeys.v10176, maskMove10), (EN.Certificate.SharedKeys.v12927, maskMove11), (EN.Certificate.SharedKeys.v13286, maskMove12), (EN.Certificate.SharedKeys.v12943, maskMove13), (EN.Certificate.SharedKeys.v13302, maskMove14), (EN.Certificate.SharedKeys.v14522, maskMove15), (EN.Certificate.SharedKeys.v14583, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (173513) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02467, maskMove0), (EN.Certificate.SharedKeys.v06184, maskMove25), (EN.Certificate.SharedKeys.v07351, maskMove99), (EN.Certificate.SharedKeys.v09647, maskMove26), (EN.Certificate.SharedKeys.v10093, maskMove20), (EN.Certificate.SharedKeys.v12356, maskMove27), (EN.Certificate.SharedKeys.v12462, maskMove97), (EN.Certificate.SharedKeys.v12857, maskMove28), (EN.Certificate.SharedKeys.v13172, maskMove24), (EN.Certificate.SharedKeys.v09700, maskMove5), (EN.Certificate.SharedKeys.v10172, maskMove6), (EN.Certificate.SharedKeys.v12923, maskMove7), (EN.Certificate.SharedKeys.v13282, maskMove8), (EN.Certificate.SharedKeys.v12943, maskMove13), (EN.Certificate.SharedKeys.v13302, maskMove14), (EN.Certificate.SharedKeys.v14522, maskMove15), (EN.Certificate.SharedKeys.v14583, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows06992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07008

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
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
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
  source := 18937
  destination := 6905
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
  source := 133625
  destination := 6905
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
  source := 150009
  destination := 39673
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
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  source := 543225
  destination := 43885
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
  source := 657913
  destination := 43885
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
  source := 674297
  destination := 48051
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
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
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
  source := 1067513
  destination := 44467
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
  source := 1182201
  destination := 44467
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
  source := 1198585
  destination := 48563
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
  source := 1575417
  destination := 48691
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
  source := 1591801
  destination := 48757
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
  source := 1706489
  destination := 48757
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
  source := 1722873
  destination := 48765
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
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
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
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-402815) 33554432, #[(⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06188, maskMove0), (EN.Certificate.SharedKeys.v16546, maskMove1), (EN.Certificate.SharedKeys.v17316, maskMove2), (EN.Certificate.SharedKeys.v18666, maskMove3), (EN.Certificate.SharedKeys.v19589, maskMove4), (EN.Certificate.SharedKeys.v18670, maskMove5), (EN.Certificate.SharedKeys.v19598, maskMove6), (EN.Certificate.SharedKeys.v22945, maskMove7), (EN.Certificate.SharedKeys.v23320, maskMove8), (EN.Certificate.SharedKeys.v22143, maskMove9), (EN.Certificate.SharedKeys.v24316, maskMove10), (EN.Certificate.SharedKeys.v25903, maskMove11), (EN.Certificate.SharedKeys.v26816, maskMove12), (EN.Certificate.SharedKeys.v25912, maskMove13), (EN.Certificate.SharedKeys.v26831, maskMove14), (EN.Certificate.SharedKeys.v30480, maskMove15), (EN.Certificate.SharedKeys.v30970, maskMove16), (EN.Certificate.SharedKeys.v25147, maskMove17), (EN.Certificate.SharedKeys.v25208, maskMove18), (EN.Certificate.SharedKeys.v28294, maskMove19), (EN.Certificate.SharedKeys.v28386, maskMove20), (EN.Certificate.SharedKeys.v28301, maskMove21), (EN.Certificate.SharedKeys.v28403, maskMove22), (EN.Certificate.SharedKeys.v31371, maskMove23), (EN.Certificate.SharedKeys.v31726, maskMove24), (EN.Certificate.SharedKeys.v32124, maskMove25), (EN.Certificate.SharedKeys.v32583, maskMove26), (EN.Certificate.SharedKeys.v32701, maskMove27), (EN.Certificate.SharedKeys.v32845, maskMove28), (EN.Certificate.SharedKeys.v32704, maskMove29), (EN.Certificate.SharedKeys.v32848, maskMove30), (EN.Certificate.SharedKeys.v32954, maskMove31), (EN.Certificate.SharedKeys.v33081, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-193539) 33554432, #[(⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06187, maskMove0), (EN.Certificate.SharedKeys.v16757, maskMove33), (EN.Certificate.SharedKeys.v17316, maskMove2), (EN.Certificate.SharedKeys.v19425, maskMove34), (EN.Certificate.SharedKeys.v19589, maskMove4), (EN.Certificate.SharedKeys.v19429, maskMove35), (EN.Certificate.SharedKeys.v19598, maskMove6), (EN.Certificate.SharedKeys.v23235, maskMove36), (EN.Certificate.SharedKeys.v23320, maskMove8), (EN.Certificate.SharedKeys.v24205, maskMove37), (EN.Certificate.SharedKeys.v24316, maskMove10), (EN.Certificate.SharedKeys.v26574, maskMove38), (EN.Certificate.SharedKeys.v26816, maskMove12), (EN.Certificate.SharedKeys.v26589, maskMove39), (EN.Certificate.SharedKeys.v26831, maskMove14), (EN.Certificate.SharedKeys.v30927, maskMove40), (EN.Certificate.SharedKeys.v30970, maskMove16), (EN.Certificate.SharedKeys.v24577, maskMove41), (EN.Certificate.SharedKeys.v25208, maskMove18), (EN.Certificate.SharedKeys.v27572, maskMove42), (EN.Certificate.SharedKeys.v28386, maskMove20), (EN.Certificate.SharedKeys.v27587, maskMove43), (EN.Certificate.SharedKeys.v28403, maskMove22), (EN.Certificate.SharedKeys.v31686, maskMove44), (EN.Certificate.SharedKeys.v31726, maskMove24), (EN.Certificate.SharedKeys.v32548, maskMove45), (EN.Certificate.SharedKeys.v32583, maskMove26), (EN.Certificate.SharedKeys.v32767, maskMove46), (EN.Certificate.SharedKeys.v32845, maskMove28), (EN.Certificate.SharedKeys.v32770, maskMove47), (EN.Certificate.SharedKeys.v32848, maskMove30), (EN.Certificate.SharedKeys.v33012, maskMove48), (EN.Certificate.SharedKeys.v33081, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-545963) 67108864, #[(⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06186, maskMove0), (EN.Certificate.SharedKeys.v18387, maskMove49), (EN.Certificate.SharedKeys.v18666, maskMove3), (EN.Certificate.SharedKeys.v19425, maskMove34), (EN.Certificate.SharedKeys.v19589, maskMove4), (EN.Certificate.SharedKeys.v22699, maskMove50), (EN.Certificate.SharedKeys.v22945, maskMove7), (EN.Certificate.SharedKeys.v23235, maskMove36), (EN.Certificate.SharedKeys.v23320, maskMove8), (EN.Certificate.SharedKeys.v25764, maskMove51), (EN.Certificate.SharedKeys.v25903, maskMove11), (EN.Certificate.SharedKeys.v26574, maskMove38), (EN.Certificate.SharedKeys.v26816, maskMove12), (EN.Certificate.SharedKeys.v30444, maskMove52), (EN.Certificate.SharedKeys.v30480, maskMove15), (EN.Certificate.SharedKeys.v30927, maskMove40), (EN.Certificate.SharedKeys.v30970, maskMove16), (EN.Certificate.SharedKeys.v27424, maskMove53), (EN.Certificate.SharedKeys.v28294, maskMove19), (EN.Certificate.SharedKeys.v27572, maskMove42), (EN.Certificate.SharedKeys.v28386, maskMove20), (EN.Certificate.SharedKeys.v31337, maskMove54), (EN.Certificate.SharedKeys.v31371, maskMove23), (EN.Certificate.SharedKeys.v31686, maskMove44), (EN.Certificate.SharedKeys.v31726, maskMove24), (EN.Certificate.SharedKeys.v32635, maskMove55), (EN.Certificate.SharedKeys.v32701, maskMove27), (EN.Certificate.SharedKeys.v32767, maskMove46), (EN.Certificate.SharedKeys.v32845, maskMove28), (EN.Certificate.SharedKeys.v32896, maskMove56), (EN.Certificate.SharedKeys.v32954, maskMove31), (EN.Certificate.SharedKeys.v33012, maskMove48), (EN.Certificate.SharedKeys.v33081, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5637) 524288, #[(⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06185, maskMove0), (EN.Certificate.SharedKeys.v18399, maskMove57), (EN.Certificate.SharedKeys.v18670, maskMove5), (EN.Certificate.SharedKeys.v19429, maskMove35), (EN.Certificate.SharedKeys.v19598, maskMove6), (EN.Certificate.SharedKeys.v22699, maskMove50), (EN.Certificate.SharedKeys.v22945, maskMove7), (EN.Certificate.SharedKeys.v23235, maskMove36), (EN.Certificate.SharedKeys.v23320, maskMove8), (EN.Certificate.SharedKeys.v25775, maskMove58), (EN.Certificate.SharedKeys.v25912, maskMove13), (EN.Certificate.SharedKeys.v26589, maskMove39), (EN.Certificate.SharedKeys.v26831, maskMove14), (EN.Certificate.SharedKeys.v30444, maskMove52), (EN.Certificate.SharedKeys.v30480, maskMove15), (EN.Certificate.SharedKeys.v30927, maskMove40), (EN.Certificate.SharedKeys.v30970, maskMove16), (EN.Certificate.SharedKeys.v27433, maskMove59), (EN.Certificate.SharedKeys.v28301, maskMove21), (EN.Certificate.SharedKeys.v27587, maskMove43), (EN.Certificate.SharedKeys.v28403, maskMove22), (EN.Certificate.SharedKeys.v31337, maskMove54), (EN.Certificate.SharedKeys.v31371, maskMove23), (EN.Certificate.SharedKeys.v31686, maskMove44), (EN.Certificate.SharedKeys.v31726, maskMove24), (EN.Certificate.SharedKeys.v32638, maskMove60), (EN.Certificate.SharedKeys.v32704, maskMove29), (EN.Certificate.SharedKeys.v32770, maskMove47), (EN.Certificate.SharedKeys.v32848, maskMove30), (EN.Certificate.SharedKeys.v32896, maskMove56), (EN.Certificate.SharedKeys.v32954, maskMove31), (EN.Certificate.SharedKeys.v33012, maskMove48), (EN.Certificate.SharedKeys.v33081, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-522141) 16777216, #[(⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06184, maskMove0), (EN.Certificate.SharedKeys.v21783, maskMove61), (EN.Certificate.SharedKeys.v22143, maskMove9), (EN.Certificate.SharedKeys.v24205, maskMove37), (EN.Certificate.SharedKeys.v24316, maskMove10), (EN.Certificate.SharedKeys.v25764, maskMove51), (EN.Certificate.SharedKeys.v25903, maskMove11), (EN.Certificate.SharedKeys.v26574, maskMove38), (EN.Certificate.SharedKeys.v26816, maskMove12), (EN.Certificate.SharedKeys.v25775, maskMove58), (EN.Certificate.SharedKeys.v25912, maskMove13), (EN.Certificate.SharedKeys.v26589, maskMove39), (EN.Certificate.SharedKeys.v26831, maskMove14), (EN.Certificate.SharedKeys.v30444, maskMove52), (EN.Certificate.SharedKeys.v30480, maskMove15), (EN.Certificate.SharedKeys.v30927, maskMove40), (EN.Certificate.SharedKeys.v30970, maskMove16), (EN.Certificate.SharedKeys.v32080, maskMove62), (EN.Certificate.SharedKeys.v32124, maskMove25), (EN.Certificate.SharedKeys.v32548, maskMove45), (EN.Certificate.SharedKeys.v32583, maskMove26), (EN.Certificate.SharedKeys.v32635, maskMove55), (EN.Certificate.SharedKeys.v32701, maskMove27), (EN.Certificate.SharedKeys.v32767, maskMove46), (EN.Certificate.SharedKeys.v32845, maskMove28), (EN.Certificate.SharedKeys.v32638, maskMove60), (EN.Certificate.SharedKeys.v32704, maskMove29), (EN.Certificate.SharedKeys.v32770, maskMove47), (EN.Certificate.SharedKeys.v32848, maskMove30), (EN.Certificate.SharedKeys.v32896, maskMove56), (EN.Certificate.SharedKeys.v32954, maskMove31), (EN.Certificate.SharedKeys.v33012, maskMove48), (EN.Certificate.SharedKeys.v33081, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-578837) 67108864, #[(⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06183, maskMove0), (EN.Certificate.SharedKeys.v24168, maskMove63), (EN.Certificate.SharedKeys.v25147, maskMove17), (EN.Certificate.SharedKeys.v24577, maskMove41), (EN.Certificate.SharedKeys.v25208, maskMove18), (EN.Certificate.SharedKeys.v27424, maskMove53), (EN.Certificate.SharedKeys.v28294, maskMove19), (EN.Certificate.SharedKeys.v27572, maskMove42), (EN.Certificate.SharedKeys.v28386, maskMove20), (EN.Certificate.SharedKeys.v27433, maskMove59), (EN.Certificate.SharedKeys.v28301, maskMove21), (EN.Certificate.SharedKeys.v27587, maskMove43), (EN.Certificate.SharedKeys.v28403, maskMove22), (EN.Certificate.SharedKeys.v31337, maskMove54), (EN.Certificate.SharedKeys.v31371, maskMove23), (EN.Certificate.SharedKeys.v31686, maskMove44), (EN.Certificate.SharedKeys.v31726, maskMove24), (EN.Certificate.SharedKeys.v32080, maskMove62), (EN.Certificate.SharedKeys.v32124, maskMove25), (EN.Certificate.SharedKeys.v32548, maskMove45), (EN.Certificate.SharedKeys.v32583, maskMove26), (EN.Certificate.SharedKeys.v32635, maskMove55), (EN.Certificate.SharedKeys.v32701, maskMove27), (EN.Certificate.SharedKeys.v32767, maskMove46), (EN.Certificate.SharedKeys.v32845, maskMove28), (EN.Certificate.SharedKeys.v32638, maskMove60), (EN.Certificate.SharedKeys.v32704, maskMove29), (EN.Certificate.SharedKeys.v32770, maskMove47), (EN.Certificate.SharedKeys.v32848, maskMove30), (EN.Certificate.SharedKeys.v32896, maskMove56), (EN.Certificate.SharedKeys.v32954, maskMove31), (EN.Certificate.SharedKeys.v33012, maskMove48), (EN.Certificate.SharedKeys.v33081, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1540361) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02422, maskMove64), (EN.Certificate.SharedKeys.v06194, maskMove65), (EN.Certificate.SharedKeys.v07360, maskMove66), (EN.Certificate.SharedKeys.v12375, maskMove67), (EN.Certificate.SharedKeys.v12473, maskMove68), (EN.Certificate.SharedKeys.v09670, maskMove69), (EN.Certificate.SharedKeys.v10142, maskMove70), (EN.Certificate.SharedKeys.v12876, maskMove71), (EN.Certificate.SharedKeys.v13235, maskMove72), (EN.Certificate.SharedKeys.v09670, maskMove73), (EN.Certificate.SharedKeys.v10142, maskMove74), (EN.Certificate.SharedKeys.v12876, maskMove75), (EN.Certificate.SharedKeys.v13235, maskMove76), (EN.Certificate.SharedKeys.v12933, maskMove77), (EN.Certificate.SharedKeys.v13292, maskMove78), (EN.Certificate.SharedKeys.v14492, maskMove79), (EN.Certificate.SharedKeys.v14553, maskMove80)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-47477) 33554432, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02432, maskMove64), (EN.Certificate.SharedKeys.v04854, maskMove81), (EN.Certificate.SharedKeys.v07298, maskMove82), (EN.Certificate.SharedKeys.v07327, maskMove83), (EN.Certificate.SharedKeys.v10052, maskMove84), (EN.Certificate.SharedKeys.v07327, maskMove85), (EN.Certificate.SharedKeys.v10052, maskMove86), (EN.Certificate.SharedKeys.v12446, maskMove87), (EN.Certificate.SharedKeys.v13140, maskMove88), (EN.Certificate.SharedKeys.v07360, maskMove66), (EN.Certificate.SharedKeys.v12473, maskMove68), (EN.Certificate.SharedKeys.v10142, maskMove70), (EN.Certificate.SharedKeys.v13235, maskMove72), (EN.Certificate.SharedKeys.v10142, maskMove74), (EN.Certificate.SharedKeys.v13235, maskMove76), (EN.Certificate.SharedKeys.v13292, maskMove78), (EN.Certificate.SharedKeys.v14553, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3181) 8388608, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02424, maskMove89), (EN.Certificate.SharedKeys.v06165, maskMove90), (EN.Certificate.SharedKeys.v07327, maskMove83), (EN.Certificate.SharedKeys.v09613, maskMove91), (EN.Certificate.SharedKeys.v10052, maskMove84), (EN.Certificate.SharedKeys.v12336, maskMove92), (EN.Certificate.SharedKeys.v12446, maskMove87), (EN.Certificate.SharedKeys.v12831, maskMove93), (EN.Certificate.SharedKeys.v13140, maskMove88), (EN.Certificate.SharedKeys.v09670, maskMove69), (EN.Certificate.SharedKeys.v10142, maskMove70), (EN.Certificate.SharedKeys.v12876, maskMove71), (EN.Certificate.SharedKeys.v13235, maskMove72), (EN.Certificate.SharedKeys.v12933, maskMove77), (EN.Certificate.SharedKeys.v13292, maskMove78), (EN.Certificate.SharedKeys.v14492, maskMove79), (EN.Certificate.SharedKeys.v14553, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3181) 8388608, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-51355) 33554432, #[(⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02428, maskMove64), (EN.Certificate.SharedKeys.v06071, maskMove94), (EN.Certificate.SharedKeys.v07298, maskMove82), (EN.Certificate.SharedKeys.v09613, maskMove91), (EN.Certificate.SharedKeys.v10052, maskMove84), (EN.Certificate.SharedKeys.v09613, maskMove95), (EN.Certificate.SharedKeys.v10052, maskMove86), (EN.Certificate.SharedKeys.v12831, maskMove93), (EN.Certificate.SharedKeys.v13140, maskMove88), (EN.Certificate.SharedKeys.v12375, maskMove67), (EN.Certificate.SharedKeys.v12473, maskMove68), (EN.Certificate.SharedKeys.v12876, maskMove71), (EN.Certificate.SharedKeys.v13235, maskMove72), (EN.Certificate.SharedKeys.v12876, maskMove75), (EN.Certificate.SharedKeys.v13235, maskMove76), (EN.Certificate.SharedKeys.v14492, maskMove79), (EN.Certificate.SharedKeys.v14553, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2057321) 67108864, #[(⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06194, maskMove0), (EN.Certificate.SharedKeys.v16547, maskMove1), (EN.Certificate.SharedKeys.v17317, maskMove2), (EN.Certificate.SharedKeys.v18672, maskMove3), (EN.Certificate.SharedKeys.v19599, maskMove4), (EN.Certificate.SharedKeys.v18672, maskMove5), (EN.Certificate.SharedKeys.v19599, maskMove6), (EN.Certificate.SharedKeys.v22948, maskMove7), (EN.Certificate.SharedKeys.v23321, maskMove8), (EN.Certificate.SharedKeys.v22134, maskMove9), (EN.Certificate.SharedKeys.v24318, maskMove10), (EN.Certificate.SharedKeys.v25905, maskMove11), (EN.Certificate.SharedKeys.v26824, maskMove12), (EN.Certificate.SharedKeys.v25905, maskMove13), (EN.Certificate.SharedKeys.v26824, maskMove14), (EN.Certificate.SharedKeys.v30481, maskMove15), (EN.Certificate.SharedKeys.v30971, maskMove16), (EN.Certificate.SharedKeys.v25149, maskMove17), (EN.Certificate.SharedKeys.v25217, maskMove18), (EN.Certificate.SharedKeys.v28303, maskMove19), (EN.Certificate.SharedKeys.v28405, maskMove20), (EN.Certificate.SharedKeys.v28303, maskMove21), (EN.Certificate.SharedKeys.v28405, maskMove22), (EN.Certificate.SharedKeys.v31372, maskMove23), (EN.Certificate.SharedKeys.v31727, maskMove24), (EN.Certificate.SharedKeys.v32125, maskMove25), (EN.Certificate.SharedKeys.v32584, maskMove26), (EN.Certificate.SharedKeys.v32705, maskMove27), (EN.Certificate.SharedKeys.v32849, maskMove28), (EN.Certificate.SharedKeys.v32705, maskMove29), (EN.Certificate.SharedKeys.v32849, maskMove30), (EN.Certificate.SharedKeys.v32955, maskMove31), (EN.Certificate.SharedKeys.v33082, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-132847) 67108864, #[(⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06193, maskMove0), (EN.Certificate.SharedKeys.v16758, maskMove33), (EN.Certificate.SharedKeys.v17317, maskMove2), (EN.Certificate.SharedKeys.v19431, maskMove34), (EN.Certificate.SharedKeys.v19599, maskMove4), (EN.Certificate.SharedKeys.v19431, maskMove35), (EN.Certificate.SharedKeys.v19599, maskMove6), (EN.Certificate.SharedKeys.v23237, maskMove36), (EN.Certificate.SharedKeys.v23321, maskMove8), (EN.Certificate.SharedKeys.v24196, maskMove37), (EN.Certificate.SharedKeys.v24318, maskMove10), (EN.Certificate.SharedKeys.v26582, maskMove38), (EN.Certificate.SharedKeys.v26824, maskMove12), (EN.Certificate.SharedKeys.v26582, maskMove39), (EN.Certificate.SharedKeys.v26824, maskMove14), (EN.Certificate.SharedKeys.v30928, maskMove40), (EN.Certificate.SharedKeys.v30971, maskMove16), (EN.Certificate.SharedKeys.v24584, maskMove41), (EN.Certificate.SharedKeys.v25217, maskMove18), (EN.Certificate.SharedKeys.v27589, maskMove42), (EN.Certificate.SharedKeys.v28405, maskMove20), (EN.Certificate.SharedKeys.v27589, maskMove43), (EN.Certificate.SharedKeys.v28405, maskMove22), (EN.Certificate.SharedKeys.v31687, maskMove44), (EN.Certificate.SharedKeys.v31727, maskMove24), (EN.Certificate.SharedKeys.v32549, maskMove45), (EN.Certificate.SharedKeys.v32584, maskMove26), (EN.Certificate.SharedKeys.v32771, maskMove46), (EN.Certificate.SharedKeys.v32849, maskMove28), (EN.Certificate.SharedKeys.v32771, maskMove47), (EN.Certificate.SharedKeys.v32849, maskMove30), (EN.Certificate.SharedKeys.v33013, maskMove48), (EN.Certificate.SharedKeys.v33082, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-161829) 67108864, #[(⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06192, maskMove96), (EN.Certificate.SharedKeys.v18404, maskMove49), (EN.Certificate.SharedKeys.v18672, maskMove3), (EN.Certificate.SharedKeys.v19431, maskMove34), (EN.Certificate.SharedKeys.v19599, maskMove4), (EN.Certificate.SharedKeys.v22702, maskMove50), (EN.Certificate.SharedKeys.v22948, maskMove7), (EN.Certificate.SharedKeys.v23237, maskMove36), (EN.Certificate.SharedKeys.v23321, maskMove8), (EN.Certificate.SharedKeys.v25777, maskMove51), (EN.Certificate.SharedKeys.v25905, maskMove11), (EN.Certificate.SharedKeys.v26582, maskMove38), (EN.Certificate.SharedKeys.v26824, maskMove12), (EN.Certificate.SharedKeys.v30445, maskMove52), (EN.Certificate.SharedKeys.v30481, maskMove15), (EN.Certificate.SharedKeys.v30928, maskMove40), (EN.Certificate.SharedKeys.v30971, maskMove16), (EN.Certificate.SharedKeys.v27428, maskMove53), (EN.Certificate.SharedKeys.v28303, maskMove19), (EN.Certificate.SharedKeys.v27589, maskMove42), (EN.Certificate.SharedKeys.v28405, maskMove20), (EN.Certificate.SharedKeys.v31338, maskMove54), (EN.Certificate.SharedKeys.v31372, maskMove23), (EN.Certificate.SharedKeys.v31687, maskMove44), (EN.Certificate.SharedKeys.v31727, maskMove24), (EN.Certificate.SharedKeys.v32639, maskMove55), (EN.Certificate.SharedKeys.v32705, maskMove27), (EN.Certificate.SharedKeys.v32771, maskMove46), (EN.Certificate.SharedKeys.v32849, maskMove28), (EN.Certificate.SharedKeys.v32897, maskMove56), (EN.Certificate.SharedKeys.v32955, maskMove31), (EN.Certificate.SharedKeys.v33013, maskMove48), (EN.Certificate.SharedKeys.v33082, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-161829) 67108864, #[(⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-56905) 33554432, #[(⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06191, maskMove0), (EN.Certificate.SharedKeys.v21771, maskMove97), (EN.Certificate.SharedKeys.v22134, maskMove9), (EN.Certificate.SharedKeys.v24196, maskMove37), (EN.Certificate.SharedKeys.v24318, maskMove10), (EN.Certificate.SharedKeys.v25777, maskMove51), (EN.Certificate.SharedKeys.v25905, maskMove11), (EN.Certificate.SharedKeys.v26582, maskMove38), (EN.Certificate.SharedKeys.v26824, maskMove12), (EN.Certificate.SharedKeys.v25777, maskMove58), (EN.Certificate.SharedKeys.v25905, maskMove13), (EN.Certificate.SharedKeys.v26582, maskMove39), (EN.Certificate.SharedKeys.v26824, maskMove14), (EN.Certificate.SharedKeys.v30445, maskMove52), (EN.Certificate.SharedKeys.v30481, maskMove15), (EN.Certificate.SharedKeys.v30928, maskMove40), (EN.Certificate.SharedKeys.v30971, maskMove16), (EN.Certificate.SharedKeys.v32057, maskMove62), (EN.Certificate.SharedKeys.v32125, maskMove25), (EN.Certificate.SharedKeys.v32549, maskMove45), (EN.Certificate.SharedKeys.v32584, maskMove26), (EN.Certificate.SharedKeys.v32639, maskMove55), (EN.Certificate.SharedKeys.v32705, maskMove27), (EN.Certificate.SharedKeys.v32771, maskMove46), (EN.Certificate.SharedKeys.v32849, maskMove28), (EN.Certificate.SharedKeys.v32639, maskMove60), (EN.Certificate.SharedKeys.v32705, maskMove29), (EN.Certificate.SharedKeys.v32771, maskMove47), (EN.Certificate.SharedKeys.v32849, maskMove30), (EN.Certificate.SharedKeys.v32897, maskMove56), (EN.Certificate.SharedKeys.v32955, maskMove31), (EN.Certificate.SharedKeys.v33013, maskMove48), (EN.Certificate.SharedKeys.v33082, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows07008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07024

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
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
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
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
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
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1628515) 67108864, #[(⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06190, maskMove0), (EN.Certificate.SharedKeys.v24169, maskMove1), (EN.Certificate.SharedKeys.v25149, maskMove2), (EN.Certificate.SharedKeys.v24584, maskMove3), (EN.Certificate.SharedKeys.v25217, maskMove4), (EN.Certificate.SharedKeys.v27428, maskMove5), (EN.Certificate.SharedKeys.v28303, maskMove6), (EN.Certificate.SharedKeys.v27589, maskMove7), (EN.Certificate.SharedKeys.v28405, maskMove8), (EN.Certificate.SharedKeys.v27428, maskMove9), (EN.Certificate.SharedKeys.v28303, maskMove10), (EN.Certificate.SharedKeys.v27589, maskMove11), (EN.Certificate.SharedKeys.v28405, maskMove12), (EN.Certificate.SharedKeys.v31338, maskMove13), (EN.Certificate.SharedKeys.v31372, maskMove14), (EN.Certificate.SharedKeys.v31687, maskMove15), (EN.Certificate.SharedKeys.v31727, maskMove16), (EN.Certificate.SharedKeys.v32057, maskMove17), (EN.Certificate.SharedKeys.v32125, maskMove18), (EN.Certificate.SharedKeys.v32549, maskMove19), (EN.Certificate.SharedKeys.v32584, maskMove20), (EN.Certificate.SharedKeys.v32639, maskMove21), (EN.Certificate.SharedKeys.v32705, maskMove22), (EN.Certificate.SharedKeys.v32771, maskMove23), (EN.Certificate.SharedKeys.v32849, maskMove24), (EN.Certificate.SharedKeys.v32639, maskMove25), (EN.Certificate.SharedKeys.v32705, maskMove26), (EN.Certificate.SharedKeys.v32771, maskMove27), (EN.Certificate.SharedKeys.v32849, maskMove28), (EN.Certificate.SharedKeys.v32897, maskMove29), (EN.Certificate.SharedKeys.v32955, maskMove30), (EN.Certificate.SharedKeys.v33013, maskMove31), (EN.Certificate.SharedKeys.v33082, maskMove32)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-340621) 16777216, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02479, maskMove33), (EN.Certificate.SharedKeys.v06200, maskMove34), (EN.Certificate.SharedKeys.v07383, maskMove35), (EN.Certificate.SharedKeys.v12386, maskMove36), (EN.Certificate.SharedKeys.v12483, maskMove37), (EN.Certificate.SharedKeys.v09689, maskMove38), (EN.Certificate.SharedKeys.v10161, maskMove39), (EN.Certificate.SharedKeys.v12903, maskMove40), (EN.Certificate.SharedKeys.v13262, maskMove41), (EN.Certificate.SharedKeys.v09689, maskMove42), (EN.Certificate.SharedKeys.v10161, maskMove43), (EN.Certificate.SharedKeys.v12903, maskMove44), (EN.Certificate.SharedKeys.v13262, maskMove45), (EN.Certificate.SharedKeys.v12958, maskMove46), (EN.Certificate.SharedKeys.v13317, maskMove47), (EN.Certificate.SharedKeys.v14527, maskMove48), (EN.Certificate.SharedKeys.v14588, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (85009) 16777216, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02489, maskMove33), (EN.Certificate.SharedKeys.v04882, maskMove50), (EN.Certificate.SharedKeys.v07321, maskMove51), (EN.Certificate.SharedKeys.v07346, maskMove52), (EN.Certificate.SharedKeys.v10106, maskMove53), (EN.Certificate.SharedKeys.v07346, maskMove54), (EN.Certificate.SharedKeys.v10106, maskMove55), (EN.Certificate.SharedKeys.v12466, maskMove56), (EN.Certificate.SharedKeys.v13184, maskMove57), (EN.Certificate.SharedKeys.v07383, maskMove35), (EN.Certificate.SharedKeys.v12483, maskMove37), (EN.Certificate.SharedKeys.v10161, maskMove39), (EN.Certificate.SharedKeys.v13262, maskMove41), (EN.Certificate.SharedKeys.v10161, maskMove43), (EN.Certificate.SharedKeys.v13262, maskMove45), (EN.Certificate.SharedKeys.v13317, maskMove47), (EN.Certificate.SharedKeys.v14588, maskMove49)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-495973) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02481, maskMove58), (EN.Certificate.SharedKeys.v06121, maskMove59), (EN.Certificate.SharedKeys.v07346, maskMove52), (EN.Certificate.SharedKeys.v09660, maskMove60), (EN.Certificate.SharedKeys.v10106, maskMove53), (EN.Certificate.SharedKeys.v12360, maskMove61), (EN.Certificate.SharedKeys.v12466, maskMove56), (EN.Certificate.SharedKeys.v12869, maskMove62), (EN.Certificate.SharedKeys.v13184, maskMove57), (EN.Certificate.SharedKeys.v09689, maskMove38), (EN.Certificate.SharedKeys.v10161, maskMove39), (EN.Certificate.SharedKeys.v12903, maskMove40), (EN.Certificate.SharedKeys.v13262, maskMove41), (EN.Certificate.SharedKeys.v12958, maskMove46), (EN.Certificate.SharedKeys.v13317, maskMove47), (EN.Certificate.SharedKeys.v14527, maskMove48), (EN.Certificate.SharedKeys.v14588, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-495973) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-220655) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02485, maskMove33), (EN.Certificate.SharedKeys.v06102, maskMove63), (EN.Certificate.SharedKeys.v07321, maskMove51), (EN.Certificate.SharedKeys.v09660, maskMove60), (EN.Certificate.SharedKeys.v10106, maskMove53), (EN.Certificate.SharedKeys.v09660, maskMove64), (EN.Certificate.SharedKeys.v10106, maskMove55), (EN.Certificate.SharedKeys.v12869, maskMove62), (EN.Certificate.SharedKeys.v13184, maskMove57), (EN.Certificate.SharedKeys.v12386, maskMove36), (EN.Certificate.SharedKeys.v12483, maskMove37), (EN.Certificate.SharedKeys.v12903, maskMove40), (EN.Certificate.SharedKeys.v13262, maskMove41), (EN.Certificate.SharedKeys.v12903, maskMove44), (EN.Certificate.SharedKeys.v13262, maskMove45), (EN.Certificate.SharedKeys.v14527, maskMove48), (EN.Certificate.SharedKeys.v14588, maskMove49)]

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
  replayPatternAt 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-12651) 1048576, #[(⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06200, maskMove0), (EN.Certificate.SharedKeys.v16548, maskMove65), (EN.Certificate.SharedKeys.v17319, maskMove66), (EN.Certificate.SharedKeys.v18673, maskMove67), (EN.Certificate.SharedKeys.v19601, maskMove68), (EN.Certificate.SharedKeys.v18673, maskMove69), (EN.Certificate.SharedKeys.v19601, maskMove70), (EN.Certificate.SharedKeys.v22949, maskMove71), (EN.Certificate.SharedKeys.v23323, maskMove72), (EN.Certificate.SharedKeys.v22137, maskMove73), (EN.Certificate.SharedKeys.v24320, maskMove74), (EN.Certificate.SharedKeys.v25908, maskMove75), (EN.Certificate.SharedKeys.v26827, maskMove76), (EN.Certificate.SharedKeys.v25908, maskMove77), (EN.Certificate.SharedKeys.v26827, maskMove78), (EN.Certificate.SharedKeys.v30483, maskMove79), (EN.Certificate.SharedKeys.v30973, maskMove80), (EN.Certificate.SharedKeys.v25151, maskMove2), (EN.Certificate.SharedKeys.v25221, maskMove4), (EN.Certificate.SharedKeys.v28306, maskMove6), (EN.Certificate.SharedKeys.v28410, maskMove8), (EN.Certificate.SharedKeys.v28306, maskMove10), (EN.Certificate.SharedKeys.v28410, maskMove12), (EN.Certificate.SharedKeys.v31374, maskMove14), (EN.Certificate.SharedKeys.v31729, maskMove16), (EN.Certificate.SharedKeys.v32126, maskMove18), (EN.Certificate.SharedKeys.v32585, maskMove20), (EN.Certificate.SharedKeys.v32706, maskMove22), (EN.Certificate.SharedKeys.v32850, maskMove24), (EN.Certificate.SharedKeys.v32706, maskMove26), (EN.Certificate.SharedKeys.v32850, maskMove28), (EN.Certificate.SharedKeys.v32956, maskMove30), (EN.Certificate.SharedKeys.v33083, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-197365) 67108864, #[(⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06199, maskMove0), (EN.Certificate.SharedKeys.v16762, maskMove81), (EN.Certificate.SharedKeys.v17319, maskMove66), (EN.Certificate.SharedKeys.v19432, maskMove82), (EN.Certificate.SharedKeys.v19601, maskMove68), (EN.Certificate.SharedKeys.v19432, maskMove83), (EN.Certificate.SharedKeys.v19601, maskMove70), (EN.Certificate.SharedKeys.v23238, maskMove84), (EN.Certificate.SharedKeys.v23323, maskMove72), (EN.Certificate.SharedKeys.v24200, maskMove85), (EN.Certificate.SharedKeys.v24320, maskMove74), (EN.Certificate.SharedKeys.v26585, maskMove86), (EN.Certificate.SharedKeys.v26827, maskMove76), (EN.Certificate.SharedKeys.v26585, maskMove87), (EN.Certificate.SharedKeys.v26827, maskMove78), (EN.Certificate.SharedKeys.v30931, maskMove88), (EN.Certificate.SharedKeys.v30973, maskMove80), (EN.Certificate.SharedKeys.v24588, maskMove3), (EN.Certificate.SharedKeys.v25221, maskMove4), (EN.Certificate.SharedKeys.v27593, maskMove7), (EN.Certificate.SharedKeys.v28410, maskMove8), (EN.Certificate.SharedKeys.v27593, maskMove11), (EN.Certificate.SharedKeys.v28410, maskMove12), (EN.Certificate.SharedKeys.v31690, maskMove15), (EN.Certificate.SharedKeys.v31729, maskMove16), (EN.Certificate.SharedKeys.v32550, maskMove19), (EN.Certificate.SharedKeys.v32585, maskMove20), (EN.Certificate.SharedKeys.v32772, maskMove23), (EN.Certificate.SharedKeys.v32850, maskMove24), (EN.Certificate.SharedKeys.v32772, maskMove27), (EN.Certificate.SharedKeys.v32850, maskMove28), (EN.Certificate.SharedKeys.v33014, maskMove31), (EN.Certificate.SharedKeys.v33083, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-485355) 67108864, #[(⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06198, maskMove89), (EN.Certificate.SharedKeys.v18398, maskMove90), (EN.Certificate.SharedKeys.v18673, maskMove67), (EN.Certificate.SharedKeys.v19432, maskMove82), (EN.Certificate.SharedKeys.v19601, maskMove68), (EN.Certificate.SharedKeys.v22703, maskMove91), (EN.Certificate.SharedKeys.v22949, maskMove71), (EN.Certificate.SharedKeys.v23238, maskMove84), (EN.Certificate.SharedKeys.v23323, maskMove72), (EN.Certificate.SharedKeys.v25774, maskMove92), (EN.Certificate.SharedKeys.v25908, maskMove75), (EN.Certificate.SharedKeys.v26585, maskMove86), (EN.Certificate.SharedKeys.v26827, maskMove76), (EN.Certificate.SharedKeys.v30448, maskMove93), (EN.Certificate.SharedKeys.v30483, maskMove79), (EN.Certificate.SharedKeys.v30931, maskMove88), (EN.Certificate.SharedKeys.v30973, maskMove80), (EN.Certificate.SharedKeys.v27431, maskMove5), (EN.Certificate.SharedKeys.v28306, maskMove6), (EN.Certificate.SharedKeys.v27593, maskMove7), (EN.Certificate.SharedKeys.v28410, maskMove8), (EN.Certificate.SharedKeys.v31341, maskMove13), (EN.Certificate.SharedKeys.v31374, maskMove14), (EN.Certificate.SharedKeys.v31690, maskMove15), (EN.Certificate.SharedKeys.v31729, maskMove16), (EN.Certificate.SharedKeys.v32640, maskMove21), (EN.Certificate.SharedKeys.v32706, maskMove22), (EN.Certificate.SharedKeys.v32772, maskMove23), (EN.Certificate.SharedKeys.v32850, maskMove24), (EN.Certificate.SharedKeys.v32898, maskMove29), (EN.Certificate.SharedKeys.v32956, maskMove30), (EN.Certificate.SharedKeys.v33014, maskMove31), (EN.Certificate.SharedKeys.v33083, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-485355) 67108864, #[(⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-559909) 67108864, #[(⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06197, maskMove0), (EN.Certificate.SharedKeys.v21776, maskMove94), (EN.Certificate.SharedKeys.v22137, maskMove73), (EN.Certificate.SharedKeys.v24200, maskMove85), (EN.Certificate.SharedKeys.v24320, maskMove74), (EN.Certificate.SharedKeys.v25774, maskMove92), (EN.Certificate.SharedKeys.v25908, maskMove75), (EN.Certificate.SharedKeys.v26585, maskMove86), (EN.Certificate.SharedKeys.v26827, maskMove76), (EN.Certificate.SharedKeys.v25774, maskMove95), (EN.Certificate.SharedKeys.v25908, maskMove77), (EN.Certificate.SharedKeys.v26585, maskMove87), (EN.Certificate.SharedKeys.v26827, maskMove78), (EN.Certificate.SharedKeys.v30448, maskMove93), (EN.Certificate.SharedKeys.v30483, maskMove79), (EN.Certificate.SharedKeys.v30931, maskMove88), (EN.Certificate.SharedKeys.v30973, maskMove80), (EN.Certificate.SharedKeys.v32064, maskMove17), (EN.Certificate.SharedKeys.v32126, maskMove18), (EN.Certificate.SharedKeys.v32550, maskMove19), (EN.Certificate.SharedKeys.v32585, maskMove20), (EN.Certificate.SharedKeys.v32640, maskMove21), (EN.Certificate.SharedKeys.v32706, maskMove22), (EN.Certificate.SharedKeys.v32772, maskMove23), (EN.Certificate.SharedKeys.v32850, maskMove24), (EN.Certificate.SharedKeys.v32640, maskMove25), (EN.Certificate.SharedKeys.v32706, maskMove26), (EN.Certificate.SharedKeys.v32772, maskMove27), (EN.Certificate.SharedKeys.v32850, maskMove28), (EN.Certificate.SharedKeys.v32898, maskMove29), (EN.Certificate.SharedKeys.v32956, maskMove30), (EN.Certificate.SharedKeys.v33014, maskMove31), (EN.Certificate.SharedKeys.v33083, maskMove32)]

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
  replayPatternAt 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-759443) 67108864, #[(⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06196, maskMove0), (EN.Certificate.SharedKeys.v24171, maskMove1), (EN.Certificate.SharedKeys.v25151, maskMove2), (EN.Certificate.SharedKeys.v24588, maskMove3), (EN.Certificate.SharedKeys.v25221, maskMove4), (EN.Certificate.SharedKeys.v27431, maskMove5), (EN.Certificate.SharedKeys.v28306, maskMove6), (EN.Certificate.SharedKeys.v27593, maskMove7), (EN.Certificate.SharedKeys.v28410, maskMove8), (EN.Certificate.SharedKeys.v27431, maskMove9), (EN.Certificate.SharedKeys.v28306, maskMove10), (EN.Certificate.SharedKeys.v27593, maskMove11), (EN.Certificate.SharedKeys.v28410, maskMove12), (EN.Certificate.SharedKeys.v31341, maskMove13), (EN.Certificate.SharedKeys.v31374, maskMove14), (EN.Certificate.SharedKeys.v31690, maskMove15), (EN.Certificate.SharedKeys.v31729, maskMove16), (EN.Certificate.SharedKeys.v32064, maskMove17), (EN.Certificate.SharedKeys.v32126, maskMove18), (EN.Certificate.SharedKeys.v32550, maskMove19), (EN.Certificate.SharedKeys.v32585, maskMove20), (EN.Certificate.SharedKeys.v32640, maskMove21), (EN.Certificate.SharedKeys.v32706, maskMove22), (EN.Certificate.SharedKeys.v32772, maskMove23), (EN.Certificate.SharedKeys.v32850, maskMove24), (EN.Certificate.SharedKeys.v32640, maskMove25), (EN.Certificate.SharedKeys.v32706, maskMove26), (EN.Certificate.SharedKeys.v32772, maskMove27), (EN.Certificate.SharedKeys.v32850, maskMove28), (EN.Certificate.SharedKeys.v32898, maskMove29), (EN.Certificate.SharedKeys.v32956, maskMove30), (EN.Certificate.SharedKeys.v33014, maskMove31), (EN.Certificate.SharedKeys.v33083, maskMove32)]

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
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2310863) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02498, maskMove33), (EN.Certificate.SharedKeys.v06206, maskMove96), (EN.Certificate.SharedKeys.v07405, maskMove54), (EN.Certificate.SharedKeys.v09736, maskMove64), (EN.Certificate.SharedKeys.v10208, maskMove55), (EN.Certificate.SharedKeys.v12410, maskMove61), (EN.Certificate.SharedKeys.v12499, maskMove97), (EN.Certificate.SharedKeys.v12987, maskMove62), (EN.Certificate.SharedKeys.v13346, maskMove57), (EN.Certificate.SharedKeys.v09736, maskMove98), (EN.Certificate.SharedKeys.v10208, maskMove99), (EN.Certificate.SharedKeys.v13028, maskMove44), (EN.Certificate.SharedKeys.v13387, maskMove45), (EN.Certificate.SharedKeys.v12987, maskMove46), (EN.Certificate.SharedKeys.v13346, maskMove47), (EN.Certificate.SharedKeys.v14534, maskMove48), (EN.Certificate.SharedKeys.v14595, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (796859) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02503, maskMove33), (EN.Certificate.SharedKeys.v04898, maskMove50), (EN.Certificate.SharedKeys.v07388, maskMove100), (EN.Certificate.SharedKeys.v07403, maskMove101), (EN.Certificate.SharedKeys.v10206, maskMove53), (EN.Certificate.SharedKeys.v07405, maskMove54), (EN.Certificate.SharedKeys.v10208, maskMove55), (EN.Certificate.SharedKeys.v12499, maskMove97), (EN.Certificate.SharedKeys.v13346, maskMove57), (EN.Certificate.SharedKeys.v07388, maskMove35), (EN.Certificate.SharedKeys.v12507, maskMove102), (EN.Certificate.SharedKeys.v10206, maskMove103), (EN.Certificate.SharedKeys.v13384, maskMove41), (EN.Certificate.SharedKeys.v10208, maskMove99), (EN.Certificate.SharedKeys.v13387, maskMove45), (EN.Certificate.SharedKeys.v13346, maskMove47), (EN.Certificate.SharedKeys.v14595, maskMove49)]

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
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-413857) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02497, maskMove104), (EN.Certificate.SharedKeys.v06109, maskMove63), (EN.Certificate.SharedKeys.v07388, maskMove100), (EN.Certificate.SharedKeys.v09734, maskMove60), (EN.Certificate.SharedKeys.v10206, maskMove53), (EN.Certificate.SharedKeys.v09736, maskMove64), (EN.Certificate.SharedKeys.v10208, maskMove55), (EN.Certificate.SharedKeys.v12987, maskMove62), (EN.Certificate.SharedKeys.v13346, maskMove57), (EN.Certificate.SharedKeys.v12424, maskMove36), (EN.Certificate.SharedKeys.v12507, maskMove102), (EN.Certificate.SharedKeys.v13025, maskMove40), (EN.Certificate.SharedKeys.v13384, maskMove41), (EN.Certificate.SharedKeys.v13028, maskMove44), (EN.Certificate.SharedKeys.v13387, maskMove45), (EN.Certificate.SharedKeys.v14534, maskMove48), (EN.Certificate.SharedKeys.v14595, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-413857) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07024
end
