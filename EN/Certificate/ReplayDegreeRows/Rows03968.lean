module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove114 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, ⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 29, 2, 4, #[0, 0, 0, 0, 2]⟩, ⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩, ⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩, ⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩, ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys29.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys58.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys220.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys61.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys121.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys122.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys123.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys126.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys633.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys635.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys659.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys663.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys693.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys695.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys700.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys763.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys922.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys923.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys954.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys955.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def keys29 : List PatternKey := [⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK29 : keys29.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys956.contains k) = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK29 k hk))⟩

def keys30 : List PatternKey := [⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK30 : keys30.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys957.contains k) = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK30 k hk))⟩

def keys31 : List PatternKey := [⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK31 : keys31.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK31 k hk))⟩

def keys32 : List PatternKey := [⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK32 : keys32.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK32 k hk))⟩

def keys33 : List PatternKey := [⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (2355 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (2355 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2417, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (2417 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (2417 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (2858 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (2858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (2859 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (2859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (2874 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (2874 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (2922 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (2922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 6820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (6820 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (6820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (6823 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (6823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (6825 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (6825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (6828 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (6828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (6829 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (6840 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (6840 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (6844 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (6844 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (7084 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (7084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (39459 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (39459 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (39463 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (39463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (39522 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (39522 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (39525 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (39525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (39526 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (39526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (39527 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (39527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (39540 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (39540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (39542 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (39654 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (39654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (41958 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (41958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (41959 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (41959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (42100 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (42100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (42101 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (42218 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (42218 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (42219 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (42219 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (42220 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (42220 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (42232 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (42232 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (42233 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (42233 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (42239 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[0, 0, 0, 0, 2]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 29, 2, 4, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 2417, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 2417, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 2858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 2858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 6820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[2]? = some ⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[2]? = some ⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-340623) 33554432, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target33, maskMove0), (target63, maskMove1), (target67, maskMove2), (target73, maskMove3), (target79, maskMove4), (target88, maskMove5), (target91, maskMove6), (target96, maskMove7), (target102, maskMove8), (target82, maskMove9), (target84, maskMove10), (target105, maskMove11), (target108, maskMove12), (target105, maskMove13), (target108, maskMove14), (target113, maskMove15), (target115, maskMove16), (target117, maskMove17), (target119, maskMove18), (target122, maskMove19), (target125, maskMove20), (target128, maskMove21), (target131, maskMove22), (target134, maskMove23), (target137, maskMove24), (target140, maskMove25), (target142, maskMove26), (target144, maskMove27), (target147, maskMove28), (target144, maskMove29), (target147, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-340623) 33554432, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target33, maskMove0), (target63, maskMove1), (target67, maskMove2), (target73, maskMove3), (target79, maskMove4), (target88, maskMove5), (target91, maskMove6), (target96, maskMove7), (target102, maskMove8), (target82, maskMove9), (target84, maskMove10), (target105, maskMove11), (target108, maskMove12), (target105, maskMove13), (target108, maskMove14), (target113, maskMove15), (target115, maskMove16), (target117, maskMove17), (target119, maskMove18), (target122, maskMove19), (target125, maskMove20), (target128, maskMove21), (target131, maskMove22), (target134, maskMove23), (target137, maskMove24), (target140, maskMove25), (target142, maskMove26), (target144, maskMove27), (target147, maskMove28), (target144, maskMove29), (target147, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-6110535) 67108864, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target32, maskMove0), (target71, maskMove33), (target95, maskMove34), (target78, maskMove35), (target101, maskMove36), (target78, maskMove37), (target101, maskMove38), (target87, maskMove39), (target112, maskMove40), (target117, maskMove17), (target119, maskMove18), (target122, maskMove19), (target125, maskMove20), (target128, maskMove21), (target131, maskMove22), (target134, maskMove23), (target137, maskMove24), (target117, maskMove41), (target119, maskMove42), (target128, maskMove43), (target131, maskMove44), (target122, maskMove45), (target125, maskMove46), (target134, maskMove47), (target137, maskMove48), (target140, maskMove25), (target142, maskMove26), (target144, maskMove27), (target147, maskMove28), (target144, maskMove29), (target147, maskMove30), (target150, maskMove31), (target152, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-4155515) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove49), (target9, maskMove50), (target13, maskMove51), (target16, maskMove52), (target18, maskMove53), (target15, maskMove54), (target19, maskMove55), (target22, maskMove56), (target23, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1684803) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove58), (target7, maskMove59), (target13, maskMove51), (target14, maskMove60), (target18, maskMove53), (target17, maskMove61), (target19, maskMove55), (target21, maskMove62), (target23, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (5716117) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove49), (target12, maskMove63), (target17, maskMove61), (target15, maskMove54), (target19, maskMove55), (target20, maskMove64), (target21, maskMove62), (target22, maskMove56), (target23, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-22613215) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove49), (target11, maskMove65), (target14, maskMove60), (target16, maskMove52), (target18, maskMove53), (target20, maskMove64), (target21, maskMove62), (target22, maskMove56), (target23, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-446875) 16777216, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove59), (target24, maskMove66), (target27, maskMove67), (target28, maskMove68), (target30, maskMove69), (target38, maskMove70), (target42, maskMove71), (target46, maskMove72), (target50, maskMove73), (target39, maskMove74), (target43, maskMove75), (target47, maskMove76), (target51, maskMove77), (target53, maskMove78), (target55, maskMove79), (target57, maskMove80), (target59, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-313159) 16777216, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove59), (target25, maskMove82), (target27, maskMove67), (target29, maskMove83), (target30, maskMove69), (target40, maskMove84), (target42, maskMove71), (target48, maskMove85), (target50, maskMove73), (target41, maskMove86), (target43, maskMove75), (target49, maskMove87), (target51, maskMove77), (target54, maskMove88), (target55, maskMove79), (target58, maskMove89), (target59, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1489799) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove59), (target35, maskMove90), (target39, maskMove74), (target41, maskMove86), (target43, maskMove75), (target45, maskMove91), (target47, maskMove76), (target49, maskMove87), (target51, maskMove77), (target52, maskMove92), (target53, maskMove78), (target54, maskMove88), (target55, maskMove79), (target56, maskMove93), (target57, maskMove80), (target58, maskMove89), (target59, maskMove81)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (1529389) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove59), (target26, maskMove94), (target28, maskMove68), (target29, maskMove83), (target30, maskMove69), (target44, maskMove95), (target46, maskMove72), (target48, maskMove85), (target50, maskMove73), (target45, maskMove91), (target47, maskMove76), (target49, maskMove87), (target51, maskMove77), (target56, maskMove93), (target57, maskMove80), (target58, maskMove89), (target59, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-7315031) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove59), (target31, maskMove96), (target38, maskMove70), (target40, maskMove84), (target42, maskMove71), (target44, maskMove95), (target46, maskMove72), (target48, maskMove85), (target50, maskMove73), (target52, maskMove92), (target53, maskMove78), (target54, maskMove88), (target55, maskMove79), (target56, maskMove93), (target57, maskMove80), (target58, maskMove89), (target59, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-6790063) 67108864, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target37, maskMove97), (target60, maskMove98), (target65, maskMove99), (target66, maskMove100), (target72, maskMove101), (target69, maskMove2), (target80, maskMove4), (target92, maskMove6), (target103, maskMove8), (target68, maskMove102), (target93, maskMove103), (target81, maskMove104), (target104, maskMove105), (target85, maskMove106), (target110, maskMove12), (target109, maskMove14), (target116, maskMove16), (target94, maskMove34), (target99, maskMove36), (target100, maskMove38), (target111, maskMove40), (target121, maskMove18), (target126, maskMove20), (target132, maskMove22), (target138, maskMove24), (target120, maskMove42), (target133, maskMove44), (target127, maskMove46), (target139, maskMove48), (target143, maskMove107), (target148, maskMove28), (target149, maskMove30), (target153, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-953) 65536, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target36, maskMove97), (target61, maskMove108), (target65, maskMove99), (target70, maskMove109), (target72, maskMove101), (target74, maskMove3), (target80, maskMove4), (target97, maskMove7), (target103, maskMove8), (target90, maskMove110), (target93, maskMove103), (target98, maskMove111), (target104, maskMove105), (target107, maskMove11), (target110, maskMove12), (target114, maskMove15), (target116, maskMove16), (target76, maskMove35), (target99, maskMove36), (target86, maskMove39), (target111, maskMove40), (target123, maskMove19), (target126, maskMove20), (target135, maskMove23), (target138, maskMove24), (target130, maskMove43), (target133, maskMove44), (target136, maskMove47), (target139, maskMove48), (target145, maskMove27), (target148, maskMove28), (target151, maskMove31), (target153, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (401015) 16777216, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target35, maskMove97), (target62, maskMove112), (target66, maskMove100), (target70, maskMove109), (target72, maskMove101), (target89, maskMove5), (target92, maskMove6), (target97, maskMove7), (target103, maskMove8), (target75, maskMove113), (target81, maskMove104), (target98, maskMove111), (target104, maskMove105), (target106, maskMove13), (target109, maskMove14), (target114, maskMove15), (target116, maskMove16), (target77, maskMove37), (target100, maskMove38), (target86, maskMove39), (target111, maskMove40), (target129, maskMove21), (target132, maskMove22), (target135, maskMove23), (target138, maskMove24), (target124, maskMove45), (target127, maskMove46), (target136, maskMove47), (target139, maskMove48), (target146, maskMove29), (target149, maskMove30), (target151, maskMove31), (target153, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2480115) 67108864, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target34, maskMove97), (target64, maskMove1), (target69, maskMove2), (target74, maskMove3), (target80, maskMove4), (target89, maskMove5), (target92, maskMove6), (target97, maskMove7), (target103, maskMove8), (target83, maskMove114), (target85, maskMove106), (target107, maskMove11), (target110, maskMove12), (target106, maskMove13), (target109, maskMove14), (target114, maskMove15), (target116, maskMove16), (target118, maskMove17), (target121, maskMove18), (target123, maskMove19), (target126, maskMove20), (target129, maskMove21), (target132, maskMove22), (target135, maskMove23), (target138, maskMove24), (target141, maskMove115), (target143, maskMove107), (target145, maskMove27), (target148, maskMove28), (target146, maskMove29), (target149, maskMove30), (target151, maskMove31), (target153, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03968
