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

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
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
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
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
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys5 : List PatternKey := [⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (2553 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (2553 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (2863 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (2863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (3065 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (3065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (6890 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (6890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (39523 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (39523 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (39539 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (39539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39673 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (41954 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (41954 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (41955 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (41955 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42419 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42419 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44467 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44467 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48563 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48690 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48690 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48755 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48755 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[23]? = some ⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[49]? = some ⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[50]? = some ⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[7]? = some ⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[8]? = some ⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[9]? = some ⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[10]? = some ⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[11]? = some ⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[13]? = some ⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[14]? = some ⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[15]? = some ⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[16]? = some ⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[17]? = some ⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[24]? = some ⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[58]? = some ⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[117]? = some ⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[9]? = some ⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[56]? = some ⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[72]? = some ⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[10]? = some ⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[17]? = some ⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[38]? = some ⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[89]? = some ⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[10]? = some ⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[24]? = some ⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[45]? = some ⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[122]? = some ⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-332413) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target15, maskMove1), (target17, maskMove2), (target21, maskMove3), (target25, maskMove4), (target28, maskMove5), (target31, maskMove6), (target35, maskMove7), (target41, maskMove8), (target22, maskMove9), (target26, maskMove10), (target37, maskMove11), (target43, maskMove12), (target38, maskMove13), (target44, maskMove14), (target46, maskMove15), (target48, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-332413) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-321521) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove17), (target14, maskMove18), (target18, maskMove19), (target29, maskMove20), (target32, maskMove21), (target22, maskMove9), (target26, maskMove10), (target37, maskMove11), (target43, maskMove12), (target22, maskMove22), (target26, maskMove23), (target37, maskMove24), (target43, maskMove25), (target38, maskMove13), (target44, maskMove14), (target46, maskMove15), (target48, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1771651) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove26), (target49, maskMove27), (target53, maskMove28), (target57, maskMove29), (target61, maskMove30), (target57, maskMove31), (target61, maskMove32), (target69, maskMove33), (target73, maskMove34), (target65, maskMove35), (target79, maskMove36), (target89, maskMove37), (target93, maskMove38), (target89, maskMove39), (target93, maskMove40), (target105, maskMove41), (target109, maskMove42), (target84, maskMove43), (target86, maskMove44), (target100, maskMove45), (target102, maskMove46), (target100, maskMove47), (target102, maskMove48), (target114, maskMove49), (target118, maskMove50), (target121, maskMove51), (target125, maskMove52), (target129, maskMove53), (target133, maskMove54), (target129, maskMove55), (target133, maskMove56), (target137, maskMove57), (target141, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (371) 524288, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove26), (target51, maskMove59), (target53, maskMove28), (target59, maskMove60), (target61, maskMove30), (target59, maskMove61), (target61, maskMove32), (target71, maskMove62), (target73, maskMove34), (target77, maskMove63), (target79, maskMove36), (target91, maskMove64), (target93, maskMove38), (target91, maskMove65), (target93, maskMove40), (target107, maskMove66), (target109, maskMove42), (target82, maskMove67), (target86, maskMove44), (target98, maskMove68), (target102, maskMove46), (target98, maskMove69), (target102, maskMove48), (target116, maskMove70), (target118, maskMove50), (target123, maskMove71), (target125, maskMove52), (target131, maskMove72), (target133, maskMove54), (target131, maskMove73), (target133, maskMove56), (target139, maskMove74), (target141, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-590687) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove75), (target55, maskMove76), (target57, maskMove29), (target59, maskMove60), (target61, maskMove30), (target67, maskMove77), (target69, maskMove33), (target71, maskMove62), (target73, maskMove34), (target87, maskMove78), (target89, maskMove37), (target91, maskMove64), (target93, maskMove38), (target103, maskMove79), (target105, maskMove41), (target107, maskMove66), (target109, maskMove42), (target96, maskMove80), (target100, maskMove45), (target98, maskMove68), (target102, maskMove46), (target112, maskMove81), (target114, maskMove49), (target116, maskMove70), (target118, maskMove50), (target127, maskMove82), (target129, maskMove53), (target131, maskMove72), (target133, maskMove54), (target135, maskMove83), (target137, maskMove57), (target139, maskMove74), (target141, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-590687) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-546343) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove26), (target63, maskMove84), (target65, maskMove35), (target77, maskMove63), (target79, maskMove36), (target87, maskMove78), (target89, maskMove37), (target91, maskMove64), (target93, maskMove38), (target87, maskMove85), (target89, maskMove39), (target91, maskMove65), (target93, maskMove40), (target103, maskMove79), (target105, maskMove41), (target107, maskMove66), (target109, maskMove42), (target119, maskMove86), (target121, maskMove51), (target123, maskMove71), (target125, maskMove52), (target127, maskMove82), (target129, maskMove53), (target131, maskMove72), (target133, maskMove54), (target127, maskMove87), (target129, maskMove55), (target131, maskMove73), (target133, maskMove56), (target135, maskMove83), (target137, maskMove57), (target139, maskMove74), (target141, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1936235) 67108864, #[(⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove26), (target76, maskMove88), (target84, maskMove43), (target82, maskMove67), (target86, maskMove44), (target96, maskMove80), (target100, maskMove45), (target98, maskMove68), (target102, maskMove46), (target96, maskMove89), (target100, maskMove47), (target98, maskMove69), (target102, maskMove48), (target112, maskMove81), (target114, maskMove49), (target116, maskMove70), (target118, maskMove50), (target119, maskMove86), (target121, maskMove51), (target123, maskMove71), (target125, maskMove52), (target127, maskMove82), (target129, maskMove53), (target131, maskMove72), (target133, maskMove54), (target127, maskMove87), (target129, maskMove55), (target131, maskMove73), (target133, maskMove56), (target135, maskMove83), (target137, maskMove57), (target139, maskMove74), (target141, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2273291) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove26), (target50, maskMove27), (target54, maskMove28), (target58, maskMove29), (target62, maskMove30), (target58, maskMove31), (target62, maskMove32), (target70, maskMove33), (target74, maskMove34), (target66, maskMove35), (target80, maskMove36), (target90, maskMove37), (target94, maskMove38), (target90, maskMove39), (target94, maskMove40), (target106, maskMove41), (target110, maskMove42), (target83, maskMove43), (target85, maskMove44), (target99, maskMove45), (target101, maskMove46), (target99, maskMove47), (target101, maskMove48), (target113, maskMove49), (target117, maskMove50), (target122, maskMove51), (target126, maskMove52), (target130, maskMove53), (target134, maskMove54), (target130, maskMove55), (target134, maskMove56), (target138, maskMove57), (target142, maskMove58)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-722665) 33554432, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove26), (target52, maskMove59), (target54, maskMove28), (target60, maskMove60), (target62, maskMove30), (target60, maskMove61), (target62, maskMove32), (target72, maskMove62), (target74, maskMove34), (target78, maskMove63), (target80, maskMove36), (target92, maskMove64), (target94, maskMove38), (target92, maskMove65), (target94, maskMove40), (target108, maskMove66), (target110, maskMove42), (target81, maskMove67), (target85, maskMove44), (target97, maskMove68), (target101, maskMove46), (target97, maskMove69), (target101, maskMove48), (target115, maskMove70), (target117, maskMove50), (target124, maskMove71), (target126, maskMove52), (target132, maskMove72), (target134, maskMove54), (target132, maskMove73), (target134, maskMove56), (target140, maskMove74), (target142, maskMove58)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (177901) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove75), (target56, maskMove76), (target58, maskMove29), (target60, maskMove60), (target62, maskMove30), (target68, maskMove77), (target70, maskMove33), (target72, maskMove62), (target74, maskMove34), (target88, maskMove78), (target90, maskMove37), (target92, maskMove64), (target94, maskMove38), (target104, maskMove79), (target106, maskMove41), (target108, maskMove66), (target110, maskMove42), (target95, maskMove80), (target99, maskMove45), (target97, maskMove68), (target101, maskMove46), (target111, maskMove81), (target113, maskMove49), (target115, maskMove70), (target117, maskMove50), (target128, maskMove82), (target130, maskMove53), (target132, maskMove72), (target134, maskMove54), (target136, maskMove83), (target138, maskMove57), (target140, maskMove74), (target142, maskMove58)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (177901) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-287335) 67108864, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove26), (target64, maskMove84), (target66, maskMove35), (target78, maskMove63), (target80, maskMove36), (target88, maskMove78), (target90, maskMove37), (target92, maskMove64), (target94, maskMove38), (target88, maskMove85), (target90, maskMove39), (target92, maskMove65), (target94, maskMove40), (target104, maskMove79), (target106, maskMove41), (target108, maskMove66), (target110, maskMove42), (target120, maskMove86), (target122, maskMove51), (target124, maskMove71), (target126, maskMove52), (target128, maskMove82), (target130, maskMove53), (target132, maskMove72), (target134, maskMove54), (target128, maskMove87), (target130, maskMove55), (target132, maskMove73), (target134, maskMove56), (target136, maskMove83), (target138, maskMove57), (target140, maskMove74), (target142, maskMove58)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (163929) 33554432, #[(⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove26), (target75, maskMove88), (target83, maskMove43), (target81, maskMove67), (target85, maskMove44), (target95, maskMove80), (target99, maskMove45), (target97, maskMove68), (target101, maskMove46), (target95, maskMove89), (target99, maskMove47), (target97, maskMove69), (target101, maskMove48), (target111, maskMove81), (target113, maskMove49), (target115, maskMove70), (target117, maskMove50), (target120, maskMove86), (target122, maskMove51), (target124, maskMove71), (target126, maskMove52), (target128, maskMove82), (target130, maskMove53), (target132, maskMove72), (target134, maskMove54), (target128, maskMove87), (target130, maskMove55), (target132, maskMove73), (target134, maskMove56), (target136, maskMove83), (target138, maskMove57), (target140, maskMove74), (target142, maskMove58)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-425113) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove17), (target13, maskMove1), (target16, maskMove2), (target19, maskMove3), (target23, maskMove4), (target27, maskMove5), (target30, maskMove6), (target33, maskMove7), (target39, maskMove8), (target20, maskMove9), (target24, maskMove10), (target34, maskMove11), (target40, maskMove12), (target36, maskMove13), (target42, maskMove14), (target45, maskMove15), (target47, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06848
