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

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys6 : List PatternKey := [⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (2553 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (2553 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (2863 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (2863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (3065 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (3065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (6890 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (6890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (39523 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (39523 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39539 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (39673 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (41954 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (41954 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (41955 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (41955 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (42419 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (42419 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44467 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44467 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48563 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48690 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48690 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48755 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48755 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[43]? = some ⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[45]? = some ⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[53]? = some ⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[61]? = some ⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[62]? = some ⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[63]? = some ⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[66]? = some ⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[70]? = some ⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys671[24]? = some ⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys671[31]? = some ⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[34]? = some ⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[44]? = some ⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[50]? = some ⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[51]? = some ⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[52]? = some ⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[53]? = some ⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[54]? = some ⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[55]? = some ⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[61]? = some ⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[116]? = some ⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[129]? = some ⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[19]? = some ⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[25]? = some ⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[48]? = some ⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[51]? = some ⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[55]? = some ⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[74]? = some ⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[85]? = some ⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[34]? = some ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[49]? = some ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[51]? = some ⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[74]? = some ⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[78]? = some ⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[91]? = some ⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[41]? = some ⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[56]? = some ⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[58]? = some ⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[107]? = some ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[111]? = some ⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[124]? = some ⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-73865) 33554432, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove0), (target83, maskMove1), (target89, maskMove2), (target88, maskMove3), (target92, maskMove4), (target103, maskMove5), (target108, maskMove6), (target106, maskMove7), (target112, maskMove8), (target103, maskMove9), (target108, maskMove10), (target106, maskMove11), (target112, maskMove12), (target117, maskMove13), (target119, maskMove14), (target121, maskMove15), (target123, maskMove16), (target125, maskMove17), (target127, maskMove18), (target129, maskMove19), (target131, maskMove20), (target133, maskMove21), (target136, maskMove22), (target139, maskMove23), (target142, maskMove24), (target133, maskMove25), (target136, maskMove26), (target139, maskMove27), (target142, maskMove28), (target145, maskMove29), (target147, maskMove30), (target149, maskMove31), (target151, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1127655) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove33), (target17, maskMove34), (target24, maskMove35), (target30, maskMove36), (target36, maskMove37), (target41, maskMove38), (target45, maskMove39), (target49, maskMove40), (target56, maskMove41), (target32, maskMove42), (target38, maskMove43), (target51, maskMove44), (target58, maskMove45), (target54, maskMove46), (target61, maskMove47), (target63, maskMove48), (target65, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1282103) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove33), (target9, maskMove50), (target22, maskMove51), (target23, maskMove52), (target35, maskMove53), (target24, maskMove35), (target36, maskMove37), (target45, maskMove39), (target56, maskMove41), (target27, maskMove54), (target46, maskMove55), (target37, maskMove56), (target57, maskMove57), (target38, maskMove43), (target58, maskMove45), (target61, maskMove47), (target65, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-277421) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove33), (target10, maskMove58), (target22, maskMove51), (target29, maskMove59), (target35, maskMove53), (target30, maskMove36), (target36, maskMove37), (target49, maskMove40), (target56, maskMove41), (target42, maskMove60), (target46, maskMove55), (target50, maskMove61), (target57, maskMove57), (target51, maskMove44), (target58, maskMove45), (target63, maskMove48), (target65, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1539273) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove33), (target20, maskMove62), (target27, maskMove54), (target42, maskMove60), (target46, maskMove55), (target31, maskMove63), (target37, maskMove56), (target50, maskMove61), (target57, maskMove57), (target32, maskMove42), (target38, maskMove43), (target51, maskMove44), (target58, maskMove45), (target54, maskMove46), (target61, maskMove47), (target63, maskMove48), (target65, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1369365) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove33), (target13, maskMove64), (target23, maskMove52), (target29, maskMove59), (target35, maskMove53), (target41, maskMove38), (target45, maskMove39), (target49, maskMove40), (target56, maskMove41), (target31, maskMove63), (target37, maskMove56), (target50, maskMove61), (target57, maskMove57), (target54, maskMove46), (target61, maskMove47), (target63, maskMove48), (target65, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2839701) 67108864, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, maskMove0), (target66, maskMove65), (target68, maskMove66), (target71, maskMove67), (target75, maskMove68), (target72, maskMove69), (target76, maskMove70), (target80, maskMove71), (target82, maskMove72), (target78, maskMove73), (target86, maskMove74), (target95, maskMove75), (target99, maskMove76), (target96, maskMove77), (target100, maskMove78), (target114, maskMove79), (target116, maskMove80), (target90, maskMove81), (target91, maskMove4), (target107, maskMove82), (target110, maskMove8), (target109, maskMove83), (target111, maskMove12), (target120, maskMove84), (target124, maskMove85), (target128, maskMove18), (target132, maskMove20), (target137, maskMove22), (target143, maskMove24), (target138, maskMove26), (target144, maskMove28), (target148, maskMove30), (target152, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-660667) 33554432, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove0), (target67, maskMove86), (target68, maskMove66), (target73, maskMove87), (target75, maskMove68), (target74, maskMove88), (target76, maskMove70), (target81, maskMove89), (target82, maskMove72), (target85, maskMove90), (target86, maskMove74), (target97, maskMove91), (target99, maskMove76), (target98, maskMove92), (target100, maskMove78), (target115, maskMove93), (target116, maskMove80), (target87, maskMove3), (target91, maskMove4), (target104, maskMove7), (target110, maskMove8), (target105, maskMove11), (target111, maskMove12), (target122, maskMove15), (target124, maskMove85), (target130, maskMove19), (target132, maskMove20), (target140, maskMove23), (target143, maskMove24), (target141, maskMove27), (target144, maskMove28), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-91911) 16777216, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove0), (target69, maskMove94), (target71, maskMove67), (target73, maskMove87), (target75, maskMove68), (target79, maskMove95), (target80, maskMove71), (target81, maskMove89), (target82, maskMove72), (target93, maskMove96), (target95, maskMove75), (target97, maskMove91), (target99, maskMove76), (target113, maskMove97), (target114, maskMove79), (target115, maskMove93), (target116, maskMove80), (target101, maskMove98), (target107, maskMove82), (target104, maskMove7), (target110, maskMove8), (target118, maskMove13), (target120, maskMove84), (target122, maskMove15), (target124, maskMove85), (target134, maskMove21), (target137, maskMove22), (target140, maskMove23), (target143, maskMove24), (target146, maskMove29), (target148, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1305749) 33554432, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove0), (target70, maskMove99), (target72, maskMove69), (target74, maskMove88), (target76, maskMove70), (target79, maskMove95), (target80, maskMove71), (target81, maskMove89), (target82, maskMove72), (target94, maskMove100), (target96, maskMove77), (target98, maskMove92), (target100, maskMove78), (target113, maskMove97), (target114, maskMove79), (target115, maskMove93), (target116, maskMove80), (target102, maskMove9), (target109, maskMove83), (target105, maskMove11), (target111, maskMove12), (target118, maskMove13), (target120, maskMove84), (target122, maskMove15), (target124, maskMove85), (target135, maskMove25), (target138, maskMove26), (target141, maskMove27), (target144, maskMove28), (target146, maskMove29), (target148, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-242513) 33554432, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove0), (target77, maskMove101), (target78, maskMove73), (target85, maskMove90), (target86, maskMove74), (target93, maskMove96), (target95, maskMove75), (target97, maskMove91), (target99, maskMove76), (target94, maskMove100), (target96, maskMove77), (target98, maskMove92), (target100, maskMove78), (target113, maskMove97), (target114, maskMove79), (target115, maskMove93), (target116, maskMove80), (target126, maskMove102), (target128, maskMove18), (target130, maskMove19), (target132, maskMove20), (target134, maskMove21), (target137, maskMove22), (target140, maskMove23), (target143, maskMove24), (target135, maskMove25), (target138, maskMove26), (target141, maskMove27), (target144, maskMove28), (target146, maskMove29), (target148, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-20153) 1048576, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove0), (target84, maskMove1), (target90, maskMove81), (target87, maskMove3), (target91, maskMove4), (target101, maskMove98), (target107, maskMove82), (target104, maskMove7), (target110, maskMove8), (target102, maskMove9), (target109, maskMove83), (target105, maskMove11), (target111, maskMove12), (target118, maskMove13), (target120, maskMove84), (target122, maskMove15), (target124, maskMove85), (target126, maskMove102), (target128, maskMove18), (target130, maskMove19), (target132, maskMove20), (target134, maskMove21), (target137, maskMove22), (target140, maskMove23), (target143, maskMove24), (target135, maskMove25), (target138, maskMove26), (target141, maskMove27), (target144, maskMove28), (target146, maskMove29), (target148, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-31367) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove33), (target18, maskMove62), (target26, maskMove54), (target43, maskMove60), (target47, maskMove55), (target33, maskMove63), (target39, maskMove56), (target52, maskMove61), (target59, maskMove57), (target33, maskMove42), (target39, maskMove43), (target52, maskMove44), (target59, maskMove45), (target53, maskMove46), (target60, maskMove47), (target62, maskMove48), (target64, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-739813) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove33), (target8, maskMove50), (target21, maskMove51), (target25, maskMove52), (target34, maskMove53), (target25, maskMove35), (target34, maskMove37), (target44, maskMove39), (target55, maskMove41), (target26, maskMove54), (target47, maskMove55), (target39, maskMove56), (target59, maskMove57), (target39, maskMove43), (target59, maskMove45), (target60, maskMove47), (target64, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-254779) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove103), (target19, maskMove64), (target25, maskMove52), (target28, maskMove59), (target34, maskMove53), (target40, maskMove38), (target44, maskMove39), (target48, maskMove40), (target55, maskMove41), (target33, maskMove63), (target39, maskMove56), (target52, maskMove61), (target59, maskMove57), (target53, maskMove46), (target60, maskMove47), (target62, maskMove48), (target64, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-254779) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06912
