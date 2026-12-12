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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows04624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 1, 6, 0, 2, 4, 5], #[3, 1, 4, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[5, 4, 3, 2, 1, 0, 6], #[5, 4, 3, 2, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[4, 1, 3, 2, 5, 0, 6], #[5, 1, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[1, 4, 2, 3, 0, 5, 6], #[4, 0, 2, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[4, 5, 2, 3, 0, 1, 6], #[4, 5, 2, 3, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys29.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩, ⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys58.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys122.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys246.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys659.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 692, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys692.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys694.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys700.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys758.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys760.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys922.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1880.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (2420 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (2420 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (2858 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (2858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (2924 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (2924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (2936 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (2936 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 6824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (6824 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (6824 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (6826 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (6826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (6840 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (6840 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (6892 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (6892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (7088 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (7088 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (7092 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (7092 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (39524 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (39524 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (39532 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (39532 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (39536 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (39536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (39540 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (39540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (39658 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (39658 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (39664 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (39664 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (42100 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (42100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (42220 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (42220 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (43814 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (43814 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (43888 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (43888 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (44336 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (44336 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (44337 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (44337 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (44340 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (44340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (44348 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (44351 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨6, 692, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[8]? = some ⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[9]? = some ⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 6824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 6824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 6824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 6824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-955995) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target12, maskMove1), (target13, maskMove2), (target26, maskMove3), (target28, maskMove4), (target29, maskMove5), (target31, maskMove6), (target37, maskMove7), (target39, maskMove8), (target27, maskMove9), (target32, maskMove10), (target36, maskMove11), (target40, maskMove12), (target43, maskMove13), (target44, maskMove14), (target47, maskMove15), (target48, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-4197727) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target14, maskMove17), (target25, maskMove18), (target26, maskMove3), (target28, maskMove4), (target34, maskMove19), (target35, maskMove20), (target37, maskMove7), (target39, maskMove8), (target33, maskMove21), (target38, maskMove22), (target36, maskMove11), (target40, maskMove12), (target45, maskMove23), (target46, maskMove24), (target47, maskMove15), (target48, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (2078087) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target15, maskMove25), (target30, maskMove26), (target27, maskMove9), (target32, maskMove10), (target33, maskMove21), (target38, maskMove22), (target36, maskMove11), (target40, maskMove12), (target41, maskMove27), (target42, maskMove28), (target43, maskMove13), (target44, maskMove14), (target45, maskMove23), (target46, maskMove24), (target47, maskMove15), (target48, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (1367181) 33554432, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, maskMove29), (target49, maskMove30), (target55, maskMove31), (target57, maskMove32), (target69, maskMove33), (target63, maskMove34), (target71, maskMove35), (target80, maskMove36), (target89, maskMove37), (target66, maskMove38), (target86, maskMove39), (target75, maskMove40), (target94, maskMove41), (target103, maskMove42), (target106, maskMove43), (target112, maskMove44), (target118, maskMove45), (target85, maskMove46), (target88, maskMove47), (target100, maskMove48), (target108, maskMove49), (target93, maskMove50), (target96, maskMove51), (target117, maskMove52), (target120, maskMove53), (target123, maskMove54), (target126, maskMove55), (target131, maskMove56), (target137, maskMove57), (target136, maskMove58), (target139, maskMove59), (target142, maskMove60), (target145, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-2419103) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, maskMove29), (target51, maskMove62), (target55, maskMove31), (target65, maskMove63), (target69, maskMove33), (target59, maskMove64), (target71, maskMove35), (target82, maskMove65), (target89, maskMove37), (target83, maskMove66), (target86, maskMove39), (target91, maskMove67), (target94, maskMove41), (target102, maskMove68), (target106, maskMove43), (target115, maskMove69), (target118, maskMove45), (target68, maskMove70), (target88, maskMove47), (target105, maskMove71), (target108, maskMove49), (target77, maskMove72), (target96, maskMove51), (target114, maskMove73), (target120, maskMove53), (target125, maskMove74), (target126, maskMove55), (target134, maskMove75), (target137, maskMove57), (target133, maskMove76), (target139, maskMove59), (target144, maskMove77), (target145, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (527231) 33554432, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove29), (target52, maskMove78), (target57, maskMove32), (target65, maskMove63), (target69, maskMove33), (target78, maskMove79), (target80, maskMove36), (target82, maskMove65), (target89, maskMove37), (target72, maskMove80), (target75, maskMove40), (target91, maskMove67), (target94, maskMove41), (target109, maskMove81), (target112, maskMove44), (target115, maskMove69), (target118, maskMove45), (target97, maskMove82), (target100, maskMove48), (target105, maskMove71), (target108, maskMove49), (target111, maskMove83), (target117, maskMove52), (target114, maskMove73), (target120, maskMove53), (target128, maskMove84), (target131, maskMove56), (target134, maskMove75), (target137, maskMove57), (target140, maskMove85), (target142, maskMove60), (target144, maskMove77), (target145, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-742165) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, maskMove29), (target54, maskMove86), (target63, maskMove34), (target59, maskMove64), (target71, maskMove35), (target78, maskMove79), (target80, maskMove36), (target82, maskMove65), (target89, maskMove37), (target99, maskMove87), (target103, maskMove42), (target102, maskMove68), (target106, maskMove43), (target109, maskMove81), (target112, maskMove44), (target115, maskMove69), (target118, maskMove45), (target74, maskMove88), (target93, maskMove50), (target77, maskMove72), (target96, maskMove51), (target111, maskMove83), (target117, maskMove52), (target114, maskMove73), (target120, maskMove53), (target130, maskMove89), (target136, maskMove58), (target133, maskMove76), (target139, maskMove59), (target140, maskMove85), (target142, maskMove60), (target144, maskMove77), (target145, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-20133) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, maskMove29), (target62, maskMove90), (target66, maskMove38), (target83, maskMove66), (target86, maskMove39), (target72, maskMove80), (target75, maskMove40), (target91, maskMove67), (target94, maskMove41), (target99, maskMove87), (target103, maskMove42), (target102, maskMove68), (target106, maskMove43), (target109, maskMove81), (target112, maskMove44), (target115, maskMove69), (target118, maskMove45), (target121, maskMove91), (target123, maskMove54), (target125, maskMove74), (target126, maskMove55), (target128, maskMove84), (target131, maskMove56), (target134, maskMove75), (target137, maskMove57), (target130, maskMove89), (target136, maskMove58), (target133, maskMove76), (target139, maskMove59), (target140, maskMove85), (target142, maskMove60), (target144, maskMove77), (target145, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1288643) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove29), (target60, maskMove92), (target85, maskMove46), (target68, maskMove70), (target88, maskMove47), (target97, maskMove82), (target100, maskMove48), (target105, maskMove71), (target108, maskMove49), (target74, maskMove88), (target93, maskMove50), (target77, maskMove72), (target96, maskMove51), (target111, maskMove83), (target117, maskMove52), (target114, maskMove73), (target120, maskMove53), (target121, maskMove91), (target123, maskMove54), (target125, maskMove74), (target126, maskMove55), (target128, maskMove84), (target131, maskMove56), (target134, maskMove75), (target137, maskMove57), (target130, maskMove89), (target136, maskMove58), (target133, maskMove76), (target139, maskMove59), (target140, maskMove85), (target142, maskMove60), (target144, maskMove77), (target145, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2286359) 33554432, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, maskMove93), (target50, maskMove30), (target56, maskMove31), (target58, maskMove32), (target70, maskMove33), (target64, maskMove34), (target70, maskMove35), (target81, maskMove36), (target90, maskMove37), (target67, maskMove94), (target87, maskMove39), (target76, maskMove40), (target95, maskMove41), (target104, maskMove42), (target107, maskMove43), (target113, maskMove44), (target119, maskMove45), (target84, maskMove46), (target87, maskMove47), (target101, maskMove48), (target107, maskMove49), (target92, maskMove50), (target95, maskMove51), (target116, maskMove52), (target119, maskMove53), (target124, maskMove54), (target127, maskMove55), (target132, maskMove56), (target138, maskMove57), (target135, maskMove58), (target138, maskMove59), (target143, maskMove60), (target146, maskMove61)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2286359) 33554432, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, maskMove93), (target50, maskMove30), (target56, maskMove31), (target58, maskMove32), (target70, maskMove33), (target64, maskMove34), (target70, maskMove35), (target81, maskMove36), (target90, maskMove37), (target67, maskMove94), (target87, maskMove39), (target76, maskMove40), (target95, maskMove41), (target104, maskMove42), (target107, maskMove43), (target113, maskMove44), (target119, maskMove45), (target84, maskMove46), (target87, maskMove47), (target101, maskMove48), (target107, maskMove49), (target92, maskMove50), (target95, maskMove51), (target116, maskMove52), (target119, maskMove53), (target124, maskMove54), (target127, maskMove55), (target132, maskMove56), (target138, maskMove57), (target135, maskMove58), (target138, maskMove59), (target143, maskMove60), (target146, maskMove61)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1106391) 67108864, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, maskMove93), (target53, maskMove78), (target58, maskMove32), (target64, maskMove63), (target70, maskMove33), (target79, maskMove79), (target81, maskMove36), (target81, maskMove65), (target90, maskMove37), (target73, maskMove80), (target76, maskMove40), (target92, maskMove67), (target95, maskMove41), (target110, maskMove81), (target113, maskMove44), (target116, maskMove69), (target119, maskMove45), (target98, maskMove82), (target101, maskMove48), (target104, maskMove71), (target107, maskMove49), (target110, maskMove83), (target116, maskMove52), (target113, maskMove73), (target119, maskMove53), (target129, maskMove84), (target132, maskMove56), (target135, maskMove75), (target138, maskMove57), (target141, maskMove85), (target143, maskMove60), (target143, maskMove77), (target146, maskMove61)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1106391) 67108864, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, maskMove93), (target53, maskMove78), (target58, maskMove32), (target64, maskMove63), (target70, maskMove33), (target79, maskMove79), (target81, maskMove36), (target81, maskMove65), (target90, maskMove37), (target73, maskMove80), (target76, maskMove40), (target92, maskMove67), (target95, maskMove41), (target110, maskMove81), (target113, maskMove44), (target116, maskMove69), (target119, maskMove45), (target98, maskMove82), (target101, maskMove48), (target104, maskMove71), (target107, maskMove49), (target110, maskMove83), (target116, maskMove52), (target113, maskMove73), (target119, maskMove53), (target129, maskMove84), (target132, maskMove56), (target135, maskMove75), (target138, maskMove57), (target141, maskMove85), (target143, maskMove60), (target143, maskMove77), (target146, maskMove61)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-343307) 16777216, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, maskMove93), (target61, maskMove95), (target67, maskMove94), (target84, maskMove66), (target87, maskMove39), (target73, maskMove80), (target76, maskMove40), (target92, maskMove67), (target95, maskMove41), (target98, maskMove87), (target104, maskMove42), (target101, maskMove68), (target107, maskMove43), (target110, maskMove81), (target113, maskMove44), (target116, maskMove69), (target119, maskMove45), (target122, maskMove96), (target124, maskMove54), (target124, maskMove97), (target127, maskMove55), (target129, maskMove84), (target132, maskMove56), (target135, maskMove75), (target138, maskMove57), (target129, maskMove98), (target135, maskMove58), (target132, maskMove76), (target138, maskMove59), (target141, maskMove85), (target143, maskMove60), (target143, maskMove77), (target146, maskMove61)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-343307) 16777216, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, maskMove93), (target61, maskMove95), (target67, maskMove94), (target84, maskMove66), (target87, maskMove39), (target73, maskMove80), (target76, maskMove40), (target92, maskMove67), (target95, maskMove41), (target98, maskMove87), (target104, maskMove42), (target101, maskMove68), (target107, maskMove43), (target110, maskMove81), (target113, maskMove44), (target116, maskMove69), (target119, maskMove45), (target122, maskMove96), (target124, maskMove54), (target124, maskMove97), (target127, maskMove55), (target129, maskMove84), (target132, maskMove56), (target135, maskMove75), (target138, maskMove57), (target129, maskMove98), (target135, maskMove58), (target132, maskMove76), (target138, maskMove59), (target141, maskMove85), (target143, maskMove60), (target143, maskMove77), (target146, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-6863863) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove99), (target1, maskMove100), (target5, maskMove101), (target7, maskMove102), (target8, maskMove103), (target6, maskMove104), (target9, maskMove105), (target10, maskMove106), (target11, maskMove107)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04624
