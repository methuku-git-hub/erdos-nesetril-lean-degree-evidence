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

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows07040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove114 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove115 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove116 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove117 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove118 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove119 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove120 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove121 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove122 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove123 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove124 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove125 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove126 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove127 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove128 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove129 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove146 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove147 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove148 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove149 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove150 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove151 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove152 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove153 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove154 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove155 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove156 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove157 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove158 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove159 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove160 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove161 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove162 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove163 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove164 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove165 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove167 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove168 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove169 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove170 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove171 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove172 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove173 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys15 : List PatternKey := [⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (7100 : ActiveMask 4) ReplayCompact.Counts6.actions144 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (2553 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (2553 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (2554 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (2554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (2863 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (2863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (2926 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (3065 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (3065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (6827 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (6890 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (6890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (6892 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (6892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (6908 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (6908 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (7154 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (7154 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (7164 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (7164 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 39523, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (39523 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (39523 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (39539 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (39539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (39541 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (39673 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (39926 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (39926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (41954 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (41954 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (41955 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (41955 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (41958 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (41958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (41966 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (41966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (42419 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (42419 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (42422 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (42422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (42486 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (42486 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (43900 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (44024 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (44024 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (44026 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (44467 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (44467 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (44474 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (44534 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (44534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def keys97 : List PatternKey := [⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK97 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys97 = true := by
  decide +kernel

def targetPart97 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys97, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK97⟩

def keys98 : List PatternKey := [⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK98 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys98 = true := by
  decide +kernel

def targetPart98 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys98, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK98⟩

def keys99 : List PatternKey := [⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK99 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys99 = true := by
  decide +kernel

def targetPart99 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys99, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK99⟩

def keys100 : List PatternKey := [⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK100 : sharedTargetsOK_seven (48563 : ActiveMask 5) keys100 = true := by
  decide +kernel

def targetPart100 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys100, sharedTargetsOK_seven_sound (48563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK100⟩

def keys101 : List PatternKey := [⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK101 : sharedTargetsOK_seven (48564 : ActiveMask 5) keys101 = true := by
  decide +kernel

def targetPart101 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys101, sharedTargetsOK_seven_sound (48564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK101⟩

def keys102 : List PatternKey := [⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK102 : sharedTargetsOK_seven (48565 : ActiveMask 5) keys102 = true := by
  decide +kernel

def targetPart102 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys102, sharedTargetsOK_seven_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK102⟩

def keys103 : List PatternKey := [⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK103 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys103 = true := by
  decide +kernel

def targetPart103 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys103, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK103⟩

def keys104 : List PatternKey := [⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK104 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys104 = true := by
  decide +kernel

def targetPart104 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys104, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK104⟩

def keys105 : List PatternKey := [⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK105 : sharedTargetsOK_seven (48628 : ActiveMask 5) keys105 = true := by
  decide +kernel

def targetPart105 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys105, sharedTargetsOK_seven_sound (48628 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK105⟩

def keys106 : List PatternKey := [⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK106 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys106 = true := by
  decide +kernel

def targetPart106 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys106, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK106⟩

def keys107 : List PatternKey := [⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK107 : sharedTargetsOK_seven (48690 : ActiveMask 5) keys107 = true := by
  decide +kernel

def targetPart107 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys107, sharedTargetsOK_seven_sound (48690 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK107⟩

def keys108 : List PatternKey := [⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK108 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys108 = true := by
  decide +kernel

def targetPart108 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys108, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK108⟩

def keys109 : List PatternKey := [⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK109 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys109 = true := by
  decide +kernel

def targetPart109 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys109, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK109⟩

def keys110 : List PatternKey := [⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK110 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys110 = true := by
  decide +kernel

def targetPart110 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys110, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK110⟩

def keys111 : List PatternKey := [⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK111 : sharedTargetsOK_seven (48755 : ActiveMask 5) keys111 = true := by
  decide +kernel

def targetPart111 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys111, sharedTargetsOK_seven_sound (48755 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK111⟩

def keys112 : List PatternKey := [⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK112 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys112 = true := by
  decide +kernel

def targetPart112 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys112, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK112⟩

def keys113 : List PatternKey := [⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK113 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys113 = true := by
  decide +kernel

def targetPart113 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys113, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK113⟩

def keys114 : List PatternKey := [⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK114 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys114 = true := by
  decide +kernel

def targetPart114 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys114, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK114⟩

def keys115 : List PatternKey := [⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK115 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys115 = true := by
  decide +kernel

def targetPart115 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys115, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK115⟩

def keys116 : List PatternKey := [⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK116 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys116 = true := by
  decide +kernel

def targetPart116 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys116, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK116⟩

def keys117 : List PatternKey := [⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK117 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys117 = true := by
  decide +kernel

def targetPart117 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys117, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK117⟩

def keys118 : List PatternKey := [⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK118 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys118 = true := by
  decide +kernel

def targetPart118 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys118, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK118⟩

def keys119 : List PatternKey := [⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK119 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys119 = true := by
  decide +kernel

def targetPart119 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys119, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK119⟩

def keys120 : List PatternKey := [⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK120 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys120 = true := by
  decide +kernel

def targetPart120 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys120, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK120⟩

def keys121 : List PatternKey := [⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK121 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys121 = true := by
  decide +kernel

def targetPart121 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys121, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK121⟩

def keys122 : List PatternKey := [⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK122 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys122 = true := by
  decide +kernel

def targetPart122 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys122, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK122⟩

def keys123 : List PatternKey := [⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK123 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys123 = true := by
  decide +kernel

def targetPart123 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys123, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK123⟩

def keys124 : List PatternKey := [⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK124 : sharedTargetsOK_seven (48824 : ActiveMask 5) keys124 = true := by
  decide +kernel

def targetPart124 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys124, sharedTargetsOK_seven_sound (48824 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK124⟩

def keys125 : List PatternKey := [⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK125 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys125 = true := by
  decide +kernel

def targetPart125 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys125, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK125⟩

def keys126 : List PatternKey := [⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK126 : sharedTargetsOK_seven (48826 : ActiveMask 5) keys126 = true := by
  decide +kernel

def targetPart126 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys126, sharedTargetsOK_seven_sound (48826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK126⟩

def keys127 : List PatternKey := [⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK127 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys127 = true := by
  decide +kernel

def targetPart127 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys127, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK127⟩

def keys128 : List PatternKey := [⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK128 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys128 = true := by
  decide +kernel

def targetPart128 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys128, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK128⟩

def keys129 : List PatternKey := [⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK129 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys129 = true := by
  decide +kernel

def targetPart129 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys129, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK129⟩

def keys130 : List PatternKey := [⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK130 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys130 = true := by
  decide +kernel

def targetPart130 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys130, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK130⟩

def keys131 : List PatternKey := [⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK131 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys131 = true := by
  decide +kernel

def targetPart131 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys131, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK131⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 207, 6, 6, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[79]? = some ⟨5, 207, 6, 6, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[72]? = some ⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[73]? = some ⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[76]? = some ⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[80]? = some ⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[85]? = some ⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[52]? = some ⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[158]? = some ⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[133]? = some ⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[134]? = some ⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[135]? = some ⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[136]? = some ⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[137]? = some ⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[3]? = some ⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[4]? = some ⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[5]? = some ⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[6]? = some ⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[177]? = some ⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[106]? = some ⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[23]? = some ⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[72]? = some ⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[115]? = some ⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[88]? = some ⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[5]? = some ⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[97]? = some ⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[122]? = some ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[107]? = some ⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[235]? = some ⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[155]? = some ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[4]? = some ⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[124]? = some ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[121]? = some ⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[214]? = some ⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[95]? = some ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[125]? = some ⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 39523, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart97.property _
    (List.mem_of_getElem? (show keys97[0]? = some ⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart98.property _
    (List.mem_of_getElem? (show keys98[0]? = some ⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart99.property _
    (List.mem_of_getElem? (show keys99[0]? = some ⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart100.property _
    (List.mem_of_getElem? (show keys100[0]? = some ⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart101.property _
    (List.mem_of_getElem? (show keys101[0]? = some ⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart102.property _
    (List.mem_of_getElem? (show keys102[0]? = some ⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart103.property _
    (List.mem_of_getElem? (show keys103[0]? = some ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart104.property _
    (List.mem_of_getElem? (show keys104[0]? = some ⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart105.property _
    (List.mem_of_getElem? (show keys105[0]? = some ⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart106.property _
    (List.mem_of_getElem? (show keys106[0]? = some ⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart107.property _
    (List.mem_of_getElem? (show keys107[0]? = some ⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart108.property _
    (List.mem_of_getElem? (show keys108[0]? = some ⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart109.property _
    (List.mem_of_getElem? (show keys109[0]? = some ⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart110.property _
    (List.mem_of_getElem? (show keys110[0]? = some ⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart111.property _
    (List.mem_of_getElem? (show keys111[0]? = some ⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart112.property _
    (List.mem_of_getElem? (show keys112[0]? = some ⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart112.property _
    (List.mem_of_getElem? (show keys112[1]? = some ⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[0]? = some ⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[1]? = some ⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart114.property _
    (List.mem_of_getElem? (show keys114[0]? = some ⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart115.property _
    (List.mem_of_getElem? (show keys115[0]? = some ⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart116.property _
    (List.mem_of_getElem? (show keys116[0]? = some ⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart117.property _
    (List.mem_of_getElem? (show keys117[0]? = some ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart118.property _
    (List.mem_of_getElem? (show keys118[0]? = some ⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart119.property _
    (List.mem_of_getElem? (show keys119[0]? = some ⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart120.property _
    (List.mem_of_getElem? (show keys120[0]? = some ⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart121.property _
    (List.mem_of_getElem? (show keys121[0]? = some ⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart122.property _
    (List.mem_of_getElem? (show keys122[0]? = some ⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart123.property _
    (List.mem_of_getElem? (show keys123[0]? = some ⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart124.property _
    (List.mem_of_getElem? (show keys124[0]? = some ⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart125.property _
    (List.mem_of_getElem? (show keys125[0]? = some ⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart126.property _
    (List.mem_of_getElem? (show keys126[0]? = some ⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart127.property _
    (List.mem_of_getElem? (show keys127[0]? = some ⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart128.property _
    (List.mem_of_getElem? (show keys128[0]? = some ⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart129.property _
    (List.mem_of_getElem? (show keys129[0]? = some ⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart130.property _
    (List.mem_of_getElem? (show keys130[0]? = some ⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart131.property _
    (List.mem_of_getElem? (show keys131[0]? = some ⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-5275135) 67108864, #[(⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 6, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target9, maskMove1), (target18, maskMove2), (target25, maskMove3), (target28, maskMove4), (target35, maskMove5), (target36, maskMove6), (target40, maskMove7), (target43, maskMove8), (target25, maskMove9), (target28, maskMove10), (target41, maskMove11), (target44, maskMove12), (target40, maskMove13), (target43, maskMove14), (target50, maskMove15), (target51, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1395875) 67108864, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove17), (target56, maskMove18), (target60, maskMove19), (target66, maskMove20), (target71, maskMove21), (target66, maskMove22), (target71, maskMove23), (target79, maskMove24), (target83, maskMove25), (target75, maskMove26), (target88, maskMove27), (target99, maskMove28), (target104, maskMove29), (target99, maskMove30), (target104, maskMove31), (target121, maskMove32), (target125, maskMove33), (target93, maskMove34), (target95, maskMove35), (target112, maskMove36), (target114, maskMove37), (target112, maskMove38), (target114, maskMove39), (target129, maskMove40), (target133, maskMove41), (target137, maskMove42), (target140, maskMove43), (target144, maskMove44), (target146, maskMove45), (target144, maskMove46), (target146, maskMove47), (target148, maskMove48), (target150, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-18839) 67108864, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove17), (target58, maskMove50), (target60, maskMove19), (target68, maskMove51), (target71, maskMove21), (target68, maskMove52), (target71, maskMove23), (target81, maskMove53), (target83, maskMove25), (target86, maskMove54), (target88, maskMove27), (target102, maskMove55), (target104, maskMove29), (target102, maskMove56), (target104, maskMove31), (target124, maskMove57), (target125, maskMove33), (target90, maskMove58), (target95, maskMove35), (target110, maskMove59), (target114, maskMove37), (target110, maskMove60), (target114, maskMove39), (target132, maskMove61), (target133, maskMove41), (target139, maskMove62), (target140, maskMove43), (target145, maskMove63), (target146, maskMove45), (target145, maskMove64), (target146, maskMove47), (target149, maskMove65), (target150, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-84749) 33554432, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove66), (target63, maskMove67), (target66, maskMove20), (target68, maskMove51), (target71, maskMove21), (target77, maskMove68), (target79, maskMove24), (target81, maskMove53), (target83, maskMove25), (target97, maskMove69), (target99, maskMove28), (target102, maskMove55), (target104, maskMove29), (target120, maskMove70), (target121, maskMove32), (target124, maskMove57), (target125, maskMove33), (target108, maskMove71), (target112, maskMove36), (target110, maskMove59), (target114, maskMove37), (target128, maskMove72), (target129, maskMove40), (target132, maskMove61), (target133, maskMove41), (target142, maskMove73), (target144, maskMove44), (target145, maskMove63), (target146, maskMove45), (target147, maskMove74), (target148, maskMove48), (target149, maskMove65), (target150, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-84749) 33554432, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1244363) 67108864, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove17), (target74, maskMove75), (target75, maskMove26), (target86, maskMove54), (target88, maskMove27), (target97, maskMove69), (target99, maskMove28), (target102, maskMove55), (target104, maskMove29), (target97, maskMove76), (target99, maskMove30), (target102, maskMove56), (target104, maskMove31), (target120, maskMove70), (target121, maskMove32), (target124, maskMove57), (target125, maskMove33), (target136, maskMove77), (target137, maskMove42), (target139, maskMove62), (target140, maskMove43), (target142, maskMove73), (target144, maskMove44), (target145, maskMove63), (target146, maskMove45), (target142, maskMove78), (target144, maskMove46), (target145, maskMove64), (target146, maskMove47), (target147, maskMove74), (target148, maskMove48), (target149, maskMove65), (target150, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-8199) 4194304, #[(⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove17), (target85, maskMove79), (target93, maskMove34), (target90, maskMove58), (target95, maskMove35), (target108, maskMove71), (target112, maskMove36), (target110, maskMove59), (target114, maskMove37), (target108, maskMove80), (target112, maskMove38), (target110, maskMove60), (target114, maskMove39), (target128, maskMove72), (target129, maskMove40), (target132, maskMove61), (target133, maskMove41), (target136, maskMove77), (target137, maskMove42), (target139, maskMove62), (target140, maskMove43), (target142, maskMove73), (target144, maskMove44), (target145, maskMove63), (target146, maskMove45), (target142, maskMove78), (target144, maskMove46), (target145, maskMove64), (target146, maskMove47), (target147, maskMove74), (target148, maskMove48), (target149, maskMove65), (target150, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (429091) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove81), (target16, maskMove82), (target23, maskMove83), (target21, maskMove84), (target32, maskMove85), (target37, maskMove86), (target38, maskMove87), (target39, maskMove88), (target47, maskMove89), (target29, maskMove90), (target45, maskMove91), (target34, maskMove92), (target49, maskMove93), (target52, maskMove94), (target53, maskMove95), (target54, maskMove96), (target55, maskMove97)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2287273) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove81), (target7, maskMove98), (target19, maskMove99), (target24, maskMove100), (target31, maskMove101), (target21, maskMove84), (target32, maskMove85), (target39, maskMove88), (target47, maskMove89), (target27, maskMove102), (target42, maskMove103), (target46, maskMove104), (target48, maskMove105), (target34, maskMove92), (target49, maskMove93), (target54, maskMove96), (target55, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2559) 65536, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove81), (target6, maskMove106), (target19, maskMove99), (target20, maskMove107), (target31, maskMove101), (target23, maskMove83), (target32, maskMove85), (target38, maskMove87), (target47, maskMove89), (target26, maskMove108), (target42, maskMove103), (target33, maskMove109), (target48, maskMove105), (target45, maskMove91), (target49, maskMove93), (target53, maskMove95), (target55, maskMove97)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-164213) 8388608, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove81), (target22, maskMove110), (target26, maskMove108), (target27, maskMove102), (target42, maskMove103), (target30, maskMove111), (target33, maskMove109), (target46, maskMove104), (target48, maskMove105), (target29, maskMove90), (target45, maskMove91), (target34, maskMove92), (target49, maskMove93), (target52, maskMove94), (target53, maskMove95), (target54, maskMove96), (target55, maskMove97)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1888193) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove81), (target17, maskMove112), (target20, maskMove107), (target24, maskMove100), (target31, maskMove101), (target37, maskMove86), (target38, maskMove87), (target39, maskMove88), (target47, maskMove89), (target30, maskMove111), (target33, maskMove109), (target46, maskMove104), (target48, maskMove105), (target52, maskMove94), (target53, maskMove95), (target54, maskMove96), (target55, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-927453) 67108864, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove113), (target57, maskMove114), (target61, maskMove115), (target65, maskMove116), (target72, maskMove117), (target67, maskMove118), (target73, maskMove119), (target80, maskMove120), (target84, maskMove121), (target76, maskMove122), (target89, maskMove123), (target98, maskMove124), (target105, maskMove125), (target101, maskMove126), (target107, maskMove127), (target123, maskMove128), (target127, maskMove129), (target94, maskMove130), (target96, maskMove131), (target113, maskMove132), (target117, maskMove133), (target116, maskMove134), (target119, maskMove135), (target131, maskMove136), (target135, maskMove137), (target138, maskMove138), (target143, maskMove139), (target152, maskMove140), (target154, maskMove141), (target156, maskMove142), (target158, maskMove143), (target160, maskMove144), (target162, maskMove145)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1472323) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove113), (target59, maskMove146), (target61, maskMove115), (target69, maskMove147), (target72, maskMove117), (target70, maskMove148), (target73, maskMove119), (target82, maskMove149), (target84, maskMove121), (target87, maskMove150), (target89, maskMove123), (target103, maskMove151), (target105, maskMove125), (target106, maskMove152), (target107, maskMove127), (target126, maskMove153), (target127, maskMove129), (target92, maskMove154), (target96, maskMove131), (target111, maskMove155), (target117, maskMove133), (target118, maskMove156), (target119, maskMove135), (target134, maskMove157), (target135, maskMove137), (target141, maskMove158), (target143, maskMove139), (target153, maskMove159), (target154, maskMove141), (target157, maskMove160), (target158, maskMove143), (target161, maskMove161), (target162, maskMove145)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (1694405) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove113), (target62, maskMove162), (target65, maskMove116), (target69, maskMove147), (target72, maskMove117), (target78, maskMove163), (target80, maskMove120), (target82, maskMove149), (target84, maskMove121), (target91, maskMove164), (target98, maskMove124), (target103, maskMove151), (target105, maskMove125), (target122, maskMove165), (target123, maskMove128), (target126, maskMove153), (target127, maskMove129), (target109, maskMove166), (target113, maskMove132), (target111, maskMove155), (target117, maskMove133), (target130, maskMove167), (target131, maskMove136), (target134, maskMove157), (target135, maskMove137), (target151, maskMove168), (target152, maskMove140), (target153, maskMove159), (target154, maskMove141), (target159, maskMove169), (target160, maskMove144), (target161, maskMove161), (target162, maskMove145)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2860781) 33554432, #[(⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove113), (target64, maskMove170), (target67, maskMove118), (target70, maskMove148), (target73, maskMove119), (target78, maskMove163), (target80, maskMove120), (target82, maskMove149), (target84, maskMove121), (target100, maskMove171), (target101, maskMove126), (target106, maskMove152), (target107, maskMove127), (target122, maskMove165), (target123, maskMove128), (target126, maskMove153), (target127, maskMove129), (target115, maskMove172), (target116, maskMove134), (target118, maskMove156), (target119, maskMove135), (target130, maskMove167), (target131, maskMove136), (target134, maskMove157), (target135, maskMove137), (target155, maskMove173), (target156, maskMove142), (target157, maskMove160), (target158, maskMove143), (target159, maskMove169), (target160, maskMove144), (target161, maskMove161), (target162, maskMove145)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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
