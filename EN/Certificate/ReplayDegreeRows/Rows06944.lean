module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06944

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
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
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
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys1 : List PatternKey := [⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (2553 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (2553 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (2863 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (2863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (3065 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (3065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (6890 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (6890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (39523 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (39523 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 39539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (39539 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (39539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (39673 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (41954 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (41954 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (41955 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (41955 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (42419 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (42419 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (44467 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (44467 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (48563 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (48563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48690 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48690 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48755 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48755 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[63]? = some ⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[64]? = some ⟨6, 761, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[69]? = some ⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[70]? = some ⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[71]? = some ⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[72]? = some ⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[73]? = some ⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[75]? = some ⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[76]? = some ⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[77]? = some ⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[78]? = some ⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[79]? = some ⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[80]? = some ⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[85]? = some ⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[86]? = some ⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 39539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[4]? = some ⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[4]? = some ⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-62439) 4194304, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target39, maskMove1), (target42, maskMove2), (target60, maskMove3), (target64, maskMove4), (target80, maskMove5), (target84, maskMove6), (target89, maskMove7), (target94, maskMove8), (target80, maskMove9), (target84, maskMove10), (target89, maskMove11), (target94, maskMove12), (target118, maskMove13), (target121, maskMove14), (target125, maskMove15), (target129, maskMove16), (target148, maskMove17), (target151, maskMove18), (target155, maskMove19), (target159, maskMove20), (target163, maskMove21), (target167, maskMove22), (target172, maskMove23), (target177, maskMove24), (target163, maskMove25), (target167, maskMove26), (target172, maskMove27), (target177, maskMove28), (target182, maskMove29), (target185, maskMove30), (target189, maskMove31), (target193, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1246021) 67108864, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target59, maskMove33), (target75, maskMove34), (target71, maskMove35), (target79, maskMove36), (target102, maskMove37), (target112, maskMove38), (target107, maskMove39), (target117, maskMove40), (target102, maskMove41), (target112, maskMove42), (target107, maskMove43), (target117, maskMove44), (target135, maskMove45), (target139, maskMove46), (target143, maskMove47), (target147, maskMove48), (target148, maskMove17), (target151, maskMove18), (target155, maskMove19), (target159, maskMove20), (target163, maskMove21), (target167, maskMove22), (target172, maskMove23), (target177, maskMove24), (target163, maskMove25), (target167, maskMove26), (target172, maskMove27), (target177, maskMove28), (target182, maskMove29), (target185, maskMove30), (target189, maskMove31), (target193, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-831435) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove0), (target15, maskMove49), (target21, maskMove50), (target27, maskMove51), (target35, maskMove52), (target27, maskMove53), (target35, maskMove54), (target48, maskMove55), (target54, maskMove56), (target43, maskMove2), (target65, maskMove4), (target85, maskMove6), (target95, maskMove8), (target85, maskMove10), (target95, maskMove12), (target122, maskMove14), (target130, maskMove16), (target72, maskMove34), (target78, maskMove36), (target109, maskMove38), (target116, maskMove40), (target109, maskMove42), (target116, maskMove44), (target136, maskMove57), (target144, maskMove58), (target152, maskMove18), (target160, maskMove20), (target168, maskMove22), (target178, maskMove24), (target168, maskMove26), (target178, maskMove28), (target186, maskMove30), (target194, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-836015) 33554432, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove0), (target20, maskMove59), (target21, maskMove50), (target31, maskMove60), (target35, maskMove52), (target31, maskMove61), (target35, maskMove54), (target51, maskMove62), (target54, maskMove56), (target61, maskMove3), (target65, maskMove4), (target90, maskMove7), (target95, maskMove8), (target90, maskMove11), (target95, maskMove12), (target126, maskMove15), (target130, maskMove16), (target70, maskMove35), (target78, maskMove36), (target106, maskMove39), (target116, maskMove40), (target106, maskMove43), (target116, maskMove44), (target140, maskMove47), (target144, maskMove58), (target156, maskMove19), (target160, maskMove20), (target173, maskMove23), (target178, maskMove24), (target173, maskMove27), (target178, maskMove28), (target190, maskMove31), (target194, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (1564455) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove63), (target25, maskMove64), (target27, maskMove51), (target31, maskMove60), (target35, maskMove52), (target46, maskMove65), (target48, maskMove55), (target51, maskMove62), (target54, maskMove56), (target81, maskMove5), (target85, maskMove6), (target90, maskMove7), (target95, maskMove8), (target119, maskMove13), (target122, maskMove14), (target126, maskMove15), (target130, maskMove16), (target101, maskMove37), (target109, maskMove38), (target106, maskMove39), (target116, maskMove40), (target133, maskMove45), (target136, maskMove57), (target140, maskMove47), (target144, maskMove58), (target164, maskMove21), (target168, maskMove22), (target173, maskMove23), (target178, maskMove24), (target183, maskMove29), (target186, maskMove30), (target190, maskMove31), (target194, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (1564455) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-4764507) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target40, maskMove1), (target43, maskMove2), (target61, maskMove3), (target65, maskMove4), (target81, maskMove5), (target85, maskMove6), (target90, maskMove7), (target95, maskMove8), (target81, maskMove9), (target85, maskMove10), (target90, maskMove11), (target95, maskMove12), (target119, maskMove13), (target122, maskMove14), (target126, maskMove15), (target130, maskMove16), (target149, maskMove66), (target152, maskMove18), (target156, maskMove19), (target160, maskMove20), (target164, maskMove21), (target168, maskMove22), (target173, maskMove23), (target178, maskMove24), (target164, maskMove25), (target168, maskMove26), (target173, maskMove27), (target178, maskMove28), (target183, maskMove29), (target186, maskMove30), (target190, maskMove31), (target194, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (100363) 4194304, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target57, maskMove33), (target72, maskMove34), (target70, maskMove35), (target78, maskMove36), (target101, maskMove37), (target109, maskMove38), (target106, maskMove39), (target116, maskMove40), (target101, maskMove41), (target109, maskMove42), (target106, maskMove43), (target116, maskMove44), (target133, maskMove45), (target136, maskMove57), (target140, maskMove47), (target144, maskMove58), (target149, maskMove66), (target152, maskMove18), (target156, maskMove19), (target160, maskMove20), (target164, maskMove21), (target168, maskMove22), (target173, maskMove23), (target178, maskMove24), (target164, maskMove25), (target168, maskMove26), (target173, maskMove27), (target178, maskMove28), (target183, maskMove29), (target186, maskMove30), (target190, maskMove31), (target194, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (123343) 67108864, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove0), (target16, maskMove49), (target22, maskMove50), (target28, maskMove51), (target36, maskMove52), (target29, maskMove53), (target37, maskMove54), (target49, maskMove55), (target55, maskMove56), (target45, maskMove2), (target66, maskMove4), (target86, maskMove6), (target96, maskMove8), (target88, maskMove10), (target98, maskMove12), (target123, maskMove14), (target131, maskMove16), (target73, maskMove34), (target76, maskMove36), (target108, maskMove67), (target113, maskMove40), (target110, maskMove42), (target114, maskMove44), (target137, maskMove57), (target145, maskMove58), (target153, maskMove18), (target161, maskMove20), (target169, maskMove22), (target179, maskMove24), (target170, maskMove26), (target180, maskMove28), (target187, maskMove30), (target195, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-353989) 67108864, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove0), (target18, maskMove59), (target22, maskMove50), (target32, maskMove60), (target36, maskMove52), (target33, maskMove61), (target37, maskMove54), (target52, maskMove62), (target55, maskMove56), (target63, maskMove3), (target66, maskMove4), (target91, maskMove7), (target96, maskMove8), (target93, maskMove11), (target98, maskMove12), (target127, maskMove15), (target131, maskMove16), (target68, maskMove35), (target76, maskMove36), (target103, maskMove39), (target113, maskMove40), (target104, maskMove43), (target114, maskMove44), (target141, maskMove47), (target145, maskMove58), (target157, maskMove19), (target161, maskMove20), (target174, maskMove23), (target179, maskMove24), (target175, maskMove27), (target180, maskMove28), (target191, maskMove31), (target195, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-11505) 8388608, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove0), (target24, maskMove68), (target28, maskMove51), (target32, maskMove60), (target36, maskMove52), (target47, maskMove65), (target49, maskMove55), (target52, maskMove62), (target55, maskMove56), (target82, maskMove5), (target86, maskMove6), (target91, maskMove7), (target96, maskMove8), (target120, maskMove13), (target123, maskMove14), (target127, maskMove15), (target131, maskMove16), (target99, maskMove69), (target108, maskMove67), (target103, maskMove39), (target113, maskMove40), (target134, maskMove45), (target137, maskMove57), (target141, maskMove47), (target145, maskMove58), (target165, maskMove21), (target169, maskMove22), (target174, maskMove23), (target179, maskMove24), (target184, maskMove29), (target187, maskMove30), (target191, maskMove31), (target195, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (51643) 4194304, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove0), (target26, maskMove70), (target29, maskMove53), (target33, maskMove61), (target37, maskMove54), (target47, maskMove65), (target49, maskMove55), (target52, maskMove62), (target55, maskMove56), (target83, maskMove9), (target88, maskMove10), (target93, maskMove11), (target98, maskMove12), (target120, maskMove13), (target123, maskMove14), (target127, maskMove15), (target131, maskMove16), (target100, maskMove41), (target110, maskMove42), (target104, maskMove43), (target114, maskMove44), (target134, maskMove45), (target137, maskMove57), (target141, maskMove47), (target145, maskMove58), (target166, maskMove25), (target170, maskMove26), (target175, maskMove27), (target180, maskMove28), (target184, maskMove29), (target187, maskMove30), (target191, maskMove31), (target195, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (633323) 33554432, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove0), (target41, maskMove1), (target45, maskMove2), (target63, maskMove3), (target66, maskMove4), (target82, maskMove5), (target86, maskMove6), (target91, maskMove7), (target96, maskMove8), (target83, maskMove9), (target88, maskMove10), (target93, maskMove11), (target98, maskMove12), (target120, maskMove13), (target123, maskMove14), (target127, maskMove15), (target131, maskMove16), (target150, maskMove66), (target153, maskMove18), (target157, maskMove19), (target161, maskMove20), (target165, maskMove21), (target169, maskMove22), (target174, maskMove23), (target179, maskMove24), (target166, maskMove25), (target170, maskMove26), (target175, maskMove27), (target180, maskMove28), (target184, maskMove29), (target187, maskMove30), (target191, maskMove31), (target195, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-63019) 16777216, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove0), (target58, maskMove33), (target73, maskMove34), (target68, maskMove35), (target76, maskMove36), (target99, maskMove69), (target108, maskMove67), (target103, maskMove39), (target113, maskMove40), (target100, maskMove41), (target110, maskMove42), (target104, maskMove43), (target114, maskMove44), (target134, maskMove45), (target137, maskMove57), (target141, maskMove47), (target145, maskMove58), (target150, maskMove66), (target153, maskMove18), (target157, maskMove19), (target161, maskMove20), (target165, maskMove21), (target169, maskMove22), (target174, maskMove23), (target179, maskMove24), (target166, maskMove25), (target170, maskMove26), (target175, maskMove27), (target180, maskMove28), (target184, maskMove29), (target187, maskMove30), (target191, maskMove31), (target195, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-535853) 16777216, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove0), (target17, maskMove49), (target23, maskMove50), (target30, maskMove51), (target38, maskMove52), (target30, maskMove53), (target38, maskMove54), (target50, maskMove55), (target56, maskMove56), (target44, maskMove2), (target67, maskMove4), (target87, maskMove6), (target97, maskMove8), (target87, maskMove10), (target97, maskMove12), (target124, maskMove14), (target132, maskMove16), (target74, maskMove34), (target77, maskMove36), (target111, maskMove38), (target115, maskMove40), (target111, maskMove42), (target115, maskMove44), (target138, maskMove57), (target146, maskMove58), (target154, maskMove18), (target162, maskMove20), (target171, maskMove22), (target181, maskMove24), (target171, maskMove26), (target181, maskMove28), (target188, maskMove30), (target196, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-452715) 16777216, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove0), (target19, maskMove59), (target23, maskMove50), (target34, maskMove60), (target38, maskMove52), (target34, maskMove61), (target38, maskMove54), (target53, maskMove62), (target56, maskMove56), (target62, maskMove3), (target67, maskMove4), (target92, maskMove7), (target97, maskMove8), (target92, maskMove11), (target97, maskMove12), (target128, maskMove15), (target132, maskMove16), (target69, maskMove35), (target77, maskMove36), (target105, maskMove39), (target115, maskMove40), (target105, maskMove43), (target115, maskMove44), (target142, maskMove47), (target146, maskMove58), (target158, maskMove19), (target162, maskMove20), (target176, maskMove23), (target181, maskMove24), (target176, maskMove27), (target181, maskMove28), (target192, maskMove31), (target196, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06944
