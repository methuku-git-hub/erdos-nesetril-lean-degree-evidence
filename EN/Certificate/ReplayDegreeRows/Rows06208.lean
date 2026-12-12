module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706335
  destination := 44862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706367
  destination := 44863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707359
  destination := 44926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707391
  destination := 44927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722719
  destination := 44926
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722751
  destination := 44927
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723743
  destination := 45054
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723775
  destination := 45055
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys1 : List PatternKey := [⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (2431 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (2431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (2927 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (2943 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (6831 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (6847 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (6907 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (6911 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7095 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7103 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (39543 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (42103 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (42111 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (42239 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (43823 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (43839 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (43901 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (43903 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44031 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44283 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44287 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44351 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (44415 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44478 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44862 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (45055 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[88]? = some ⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[89]? = some ⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[90]? = some ⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[95]? = some ⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[96]? = some ⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[97]? = some ⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[98]? = some ⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[100]? = some ⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[101]? = some ⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[102]? = some ⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[103]? = some ⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[110]? = some ⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[4]? = some ⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[5]? = some ⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1601075) 67108864, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target21, maskMove1), (target25, maskMove2), (target35, maskMove3), (target39, maskMove4), (target45, maskMove5), (target49, maskMove6), (target55, maskMove7), (target59, maskMove8), (target82, maskMove9), (target85, maskMove10), (target88, maskMove11), (target92, maskMove12), (target89, maskMove13), (target93, maskMove14), (target98, maskMove15), (target101, maskMove16), (target112, maskMove17), (target116, maskMove18), (target122, maskMove19), (target126, maskMove20), (target132, maskMove21), (target136, maskMove22), (target142, maskMove23), (target146, maskMove24), (target152, maskMove25), (target155, maskMove26), (target159, maskMove27), (target163, maskMove28), (target160, maskMove29), (target164, maskMove30), (target169, maskMove31), (target172, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1311705) 67108864, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target22, maskMove33), (target26, maskMove34), (target46, maskMove35), (target50, maskMove36), (target36, maskMove37), (target40, maskMove38), (target56, maskMove39), (target60, maskMove40), (target82, maskMove9), (target85, maskMove10), (target88, maskMove11), (target92, maskMove12), (target89, maskMove13), (target93, maskMove14), (target98, maskMove15), (target101, maskMove16), (target115, maskMove41), (target120, maskMove42), (target133, maskMove43), (target137, maskMove44), (target125, maskMove45), (target130, maskMove46), (target143, maskMove47), (target147, maskMove48), (target152, maskMove25), (target155, maskMove26), (target159, maskMove27), (target163, maskMove28), (target160, maskMove29), (target164, maskMove30), (target169, maskMove31), (target172, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-87669) 33554432, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target67, maskMove49), (target71, maskMove50), (target74, maskMove51), (target80, maskMove52), (target75, maskMove53), (target81, maskMove54), (target107, maskMove55), (target111, maskMove56), (target112, maskMove17), (target116, maskMove18), (target122, maskMove19), (target126, maskMove20), (target132, maskMove21), (target136, maskMove22), (target142, maskMove23), (target146, maskMove24), (target115, maskMove41), (target120, maskMove42), (target133, maskMove43), (target137, maskMove44), (target125, maskMove45), (target130, maskMove46), (target143, maskMove47), (target147, maskMove48), (target152, maskMove25), (target155, maskMove26), (target159, maskMove27), (target163, maskMove28), (target160, maskMove29), (target164, maskMove30), (target169, maskMove31), (target172, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-716735) 67108864, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove0), (target12, maskMove57), (target17, maskMove58), (target17, maskMove59), (target32, maskMove60), (target27, maskMove61), (target41, maskMove4), (target51, maskMove6), (target61, maskMove8), (target27, maskMove62), (target51, maskMove36), (target41, maskMove38), (target61, maskMove40), (target86, maskMove10), (target94, maskMove12), (target94, maskMove14), (target102, maskMove16), (target68, maskMove50), (target76, maskMove63), (target76, maskMove54), (target108, maskMove64), (target117, maskMove18), (target127, maskMove20), (target138, maskMove22), (target148, maskMove24), (target117, maskMove65), (target138, maskMove44), (target127, maskMove66), (target148, maskMove48), (target156, maskMove26), (target165, maskMove28), (target165, maskMove30), (target173, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1034771) 67108864, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove67), (target15, maskMove68), (target17, maskMove58), (target30, maskMove69), (target32, maskMove60), (target37, maskMove3), (target41, maskMove4), (target57, maskMove7), (target61, maskMove8), (target47, maskMove35), (target51, maskMove36), (target57, maskMove39), (target61, maskMove40), (target90, maskMove11), (target94, maskMove12), (target99, maskMove15), (target102, maskMove16), (target72, maskMove51), (target76, maskMove63), (target105, maskMove55), (target108, maskMove64), (target123, maskMove19), (target127, maskMove20), (target144, maskMove23), (target148, maskMove24), (target134, maskMove43), (target138, maskMove44), (target144, maskMove47), (target148, maskMove48), (target161, maskMove27), (target165, maskMove28), (target170, maskMove31), (target173, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1034771) 67108864, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove67), (target15, maskMove68), (target17, maskMove58), (target30, maskMove69), (target32, maskMove60), (target37, maskMove3), (target41, maskMove4), (target57, maskMove7), (target61, maskMove8), (target47, maskMove35), (target51, maskMove36), (target57, maskMove39), (target61, maskMove40), (target90, maskMove11), (target94, maskMove12), (target99, maskMove15), (target102, maskMove16), (target72, maskMove51), (target76, maskMove63), (target105, maskMove55), (target108, maskMove64), (target123, maskMove19), (target127, maskMove20), (target144, maskMove23), (target148, maskMove24), (target134, maskMove43), (target138, maskMove44), (target144, maskMove47), (target148, maskMove48), (target161, maskMove27), (target165, maskMove28), (target170, maskMove31), (target173, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-116571) 16777216, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove67), (target23, maskMove1), (target27, maskMove61), (target37, maskMove3), (target41, maskMove4), (target47, maskMove5), (target51, maskMove6), (target57, maskMove7), (target61, maskMove8), (target83, maskMove9), (target86, maskMove10), (target90, maskMove11), (target94, maskMove12), (target90, maskMove13), (target94, maskMove14), (target99, maskMove15), (target102, maskMove16), (target113, maskMove17), (target117, maskMove18), (target123, maskMove19), (target127, maskMove20), (target134, maskMove21), (target138, maskMove22), (target144, maskMove23), (target148, maskMove24), (target153, maskMove25), (target156, maskMove26), (target161, maskMove27), (target165, maskMove28), (target161, maskMove29), (target165, maskMove30), (target170, maskMove31), (target173, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-116571) 16777216, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove67), (target23, maskMove1), (target27, maskMove61), (target37, maskMove3), (target41, maskMove4), (target47, maskMove5), (target51, maskMove6), (target57, maskMove7), (target61, maskMove8), (target83, maskMove9), (target86, maskMove10), (target90, maskMove11), (target94, maskMove12), (target90, maskMove13), (target94, maskMove14), (target99, maskMove15), (target102, maskMove16), (target113, maskMove17), (target117, maskMove18), (target123, maskMove19), (target127, maskMove20), (target134, maskMove21), (target138, maskMove22), (target144, maskMove23), (target148, maskMove24), (target153, maskMove25), (target156, maskMove26), (target161, maskMove27), (target165, maskMove28), (target161, maskMove29), (target165, maskMove30), (target170, maskMove31), (target173, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-253875) 33554432, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target65, maskMove49), (target68, maskMove50), (target72, maskMove51), (target76, maskMove63), (target72, maskMove53), (target76, maskMove54), (target105, maskMove55), (target108, maskMove64), (target113, maskMove17), (target117, maskMove18), (target123, maskMove19), (target127, maskMove20), (target134, maskMove21), (target138, maskMove22), (target144, maskMove23), (target148, maskMove24), (target113, maskMove41), (target117, maskMove65), (target134, maskMove43), (target138, maskMove44), (target123, maskMove45), (target127, maskMove66), (target144, maskMove47), (target148, maskMove48), (target153, maskMove25), (target156, maskMove26), (target161, maskMove27), (target165, maskMove28), (target161, maskMove29), (target165, maskMove30), (target170, maskMove31), (target173, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-184047) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove0), (target13, maskMove57), (target18, maskMove58), (target18, maskMove59), (target33, maskMove60), (target28, maskMove61), (target42, maskMove4), (target52, maskMove6), (target62, maskMove8), (target28, maskMove62), (target52, maskMove36), (target42, maskMove38), (target62, maskMove40), (target87, maskMove70), (target95, maskMove12), (target95, maskMove14), (target103, maskMove16), (target69, maskMove50), (target77, maskMove63), (target77, maskMove54), (target109, maskMove64), (target118, maskMove18), (target128, maskMove20), (target139, maskMove22), (target149, maskMove24), (target118, maskMove65), (target139, maskMove44), (target128, maskMove66), (target149, maskMove48), (target157, maskMove26), (target166, maskMove28), (target166, maskMove30), (target174, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-271477) 33554432, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove67), (target16, maskMove68), (target18, maskMove58), (target31, maskMove69), (target33, maskMove60), (target38, maskMove3), (target42, maskMove4), (target58, maskMove7), (target62, maskMove8), (target48, maskMove35), (target52, maskMove36), (target58, maskMove39), (target62, maskMove40), (target91, maskMove11), (target95, maskMove12), (target100, maskMove15), (target103, maskMove16), (target73, maskMove51), (target77, maskMove63), (target106, maskMove55), (target109, maskMove64), (target124, maskMove19), (target128, maskMove20), (target145, maskMove23), (target149, maskMove24), (target135, maskMove43), (target139, maskMove44), (target145, maskMove47), (target149, maskMove48), (target162, maskMove27), (target166, maskMove28), (target171, maskMove31), (target174, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-271477) 33554432, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove67), (target16, maskMove68), (target18, maskMove58), (target31, maskMove69), (target33, maskMove60), (target38, maskMove3), (target42, maskMove4), (target58, maskMove7), (target62, maskMove8), (target48, maskMove35), (target52, maskMove36), (target58, maskMove39), (target62, maskMove40), (target91, maskMove11), (target95, maskMove12), (target100, maskMove15), (target103, maskMove16), (target73, maskMove51), (target77, maskMove63), (target106, maskMove55), (target109, maskMove64), (target124, maskMove19), (target128, maskMove20), (target145, maskMove23), (target149, maskMove24), (target135, maskMove43), (target139, maskMove44), (target145, maskMove47), (target149, maskMove48), (target162, maskMove27), (target166, maskMove28), (target171, maskMove31), (target174, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3332009) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove67), (target24, maskMove1), (target28, maskMove61), (target38, maskMove3), (target42, maskMove4), (target48, maskMove5), (target52, maskMove6), (target58, maskMove7), (target62, maskMove8), (target84, maskMove9), (target87, maskMove70), (target91, maskMove11), (target95, maskMove12), (target91, maskMove13), (target95, maskMove14), (target100, maskMove15), (target103, maskMove16), (target114, maskMove17), (target118, maskMove18), (target124, maskMove19), (target128, maskMove20), (target135, maskMove21), (target139, maskMove22), (target145, maskMove23), (target149, maskMove24), (target154, maskMove25), (target157, maskMove26), (target162, maskMove27), (target166, maskMove28), (target162, maskMove29), (target166, maskMove30), (target171, maskMove31), (target174, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3332009) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove67), (target24, maskMove1), (target28, maskMove61), (target38, maskMove3), (target42, maskMove4), (target48, maskMove5), (target52, maskMove6), (target58, maskMove7), (target62, maskMove8), (target84, maskMove9), (target87, maskMove70), (target91, maskMove11), (target95, maskMove12), (target91, maskMove13), (target95, maskMove14), (target100, maskMove15), (target103, maskMove16), (target114, maskMove17), (target118, maskMove18), (target124, maskMove19), (target128, maskMove20), (target135, maskMove21), (target139, maskMove22), (target145, maskMove23), (target149, maskMove24), (target154, maskMove25), (target157, maskMove26), (target162, maskMove27), (target166, maskMove28), (target162, maskMove29), (target166, maskMove30), (target171, maskMove31), (target174, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (154433) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove0), (target66, maskMove49), (target69, maskMove50), (target73, maskMove51), (target77, maskMove63), (target73, maskMove53), (target77, maskMove54), (target106, maskMove55), (target109, maskMove64), (target114, maskMove17), (target118, maskMove18), (target124, maskMove19), (target128, maskMove20), (target135, maskMove21), (target139, maskMove22), (target145, maskMove23), (target149, maskMove24), (target114, maskMove41), (target118, maskMove65), (target135, maskMove43), (target139, maskMove44), (target124, maskMove45), (target128, maskMove66), (target145, maskMove47), (target149, maskMove48), (target154, maskMove25), (target157, maskMove26), (target162, maskMove27), (target166, maskMove28), (target162, maskMove29), (target166, maskMove30), (target171, maskMove31), (target174, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1427695) 67108864, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove0), (target14, maskMove57), (target19, maskMove58), (target20, maskMove59), (target34, maskMove60), (target29, maskMove61), (target43, maskMove4), (target53, maskMove6), (target63, maskMove8), (target28, maskMove34), (target54, maskMove36), (target44, maskMove38), (target64, maskMove40), (target87, maskMove71), (target96, maskMove12), (target97, maskMove14), (target104, maskMove16), (target70, maskMove50), (target78, maskMove63), (target79, maskMove54), (target110, maskMove64), (target119, maskMove18), (target129, maskMove20), (target140, maskMove22), (target150, maskMove24), (target121, maskMove65), (target141, maskMove44), (target131, maskMove66), (target151, maskMove48), (target158, maskMove26), (target167, maskMove28), (target168, maskMove30), (target175, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06208
