module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows04752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, ⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, ⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, ⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys126.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys246.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys254.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys693.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys766.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys922.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys926.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys954.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys956.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1751.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1789.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2012.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (2421 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (2421 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (2922 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (2922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (2925 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (2925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (2938 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (2938 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (6827 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (6828 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (6828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (6844 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (6844 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (6893 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (6893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (7092 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (7092 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (39525 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (39525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (39533 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (39533 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (39538 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (39538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (39542 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (39659 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (39659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (42218 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (42218 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (43815 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (43815 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (43879 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (43879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44340 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44403 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44403 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (44404 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (44404 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (44412 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (44412 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (44415 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[3]? = some ⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[3]? = some ⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-653341) 8388608, #[(⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target27, maskMove1), (target29, maskMove2), (target32, maskMove3), (target34, maskMove4), (target38, maskMove5), (target42, maskMove6), (target46, maskMove7), (target50, maskMove8), (target40, maskMove9), (target44, maskMove10), (target48, maskMove11), (target52, maskMove12), (target54, maskMove13), (target56, maskMove14), (target58, maskMove15), (target60, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-309109) 4194304, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove17), (target62, maskMove18), (target70, maskMove19), (target72, maskMove20), (target86, maskMove21), (target76, maskMove22), (target88, maskMove23), (target100, maskMove24), (target112, maskMove25), (target82, maskMove26), (target108, maskMove27), (target94, maskMove28), (target118, maskMove29), (target130, maskMove30), (target134, maskMove31), (target142, maskMove32), (target150, maskMove33), (target106, maskMove34), (target110, maskMove35), (target127, maskMove36), (target136, maskMove37), (target116, maskMove38), (target120, maskMove39), (target148, maskMove40), (target152, maskMove41), (target155, maskMove42), (target159, maskMove43), (target165, maskMove44), (target173, maskMove45), (target171, maskMove46), (target175, maskMove47), (target179, maskMove48), (target183, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-4304557) 67108864, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove17), (target64, maskMove50), (target70, maskMove19), (target78, maskMove51), (target86, maskMove21), (target74, maskMove52), (target88, maskMove23), (target102, maskMove53), (target112, maskMove25), (target104, maskMove54), (target108, maskMove27), (target114, maskMove55), (target118, maskMove29), (target128, maskMove56), (target134, maskMove31), (target146, maskMove57), (target150, maskMove33), (target84, maskMove58), (target110, maskMove35), (target132, maskMove59), (target136, maskMove37), (target96, maskMove60), (target120, maskMove39), (target144, maskMove61), (target152, maskMove41), (target157, maskMove62), (target159, maskMove43), (target169, maskMove63), (target173, maskMove45), (target167, maskMove64), (target175, maskMove47), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-917585) 8388608, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove17), (target68, maskMove66), (target72, maskMove20), (target78, maskMove51), (target86, maskMove21), (target98, maskMove67), (target100, maskMove24), (target102, maskMove53), (target112, maskMove25), (target90, maskMove68), (target94, maskMove28), (target114, maskMove55), (target118, maskMove29), (target138, maskMove69), (target142, maskMove32), (target146, maskMove57), (target150, maskMove33), (target125, maskMove70), (target127, maskMove36), (target132, maskMove59), (target136, maskMove37), (target140, maskMove71), (target148, maskMove40), (target144, maskMove61), (target152, maskMove41), (target161, maskMove72), (target165, maskMove44), (target169, maskMove63), (target173, maskMove45), (target177, maskMove73), (target179, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-178649) 4194304, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove17), (target66, maskMove74), (target76, maskMove22), (target74, maskMove52), (target88, maskMove23), (target98, maskMove67), (target100, maskMove24), (target102, maskMove53), (target112, maskMove25), (target122, maskMove75), (target130, maskMove30), (target128, maskMove56), (target134, maskMove31), (target138, maskMove69), (target142, maskMove32), (target146, maskMove57), (target150, maskMove33), (target92, maskMove76), (target116, maskMove38), (target96, maskMove60), (target120, maskMove39), (target140, maskMove71), (target148, maskMove40), (target144, maskMove61), (target152, maskMove41), (target163, maskMove77), (target171, maskMove46), (target167, maskMove64), (target175, maskMove47), (target177, maskMove73), (target179, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1656749) 67108864, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove17), (target80, maskMove78), (target82, maskMove26), (target104, maskMove54), (target108, maskMove27), (target90, maskMove68), (target94, maskMove28), (target114, maskMove55), (target118, maskMove29), (target122, maskMove75), (target130, maskMove30), (target128, maskMove56), (target134, maskMove31), (target138, maskMove69), (target142, maskMove32), (target146, maskMove57), (target150, maskMove33), (target154, maskMove79), (target155, maskMove42), (target157, maskMove62), (target159, maskMove43), (target161, maskMove72), (target165, maskMove44), (target169, maskMove63), (target173, maskMove45), (target163, maskMove77), (target171, maskMove46), (target167, maskMove64), (target175, maskMove47), (target177, maskMove73), (target179, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (179255) 4194304, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove17), (target81, maskMove80), (target106, maskMove34), (target84, maskMove58), (target110, maskMove35), (target125, maskMove70), (target127, maskMove36), (target132, maskMove59), (target136, maskMove37), (target92, maskMove76), (target116, maskMove38), (target96, maskMove60), (target120, maskMove39), (target140, maskMove71), (target148, maskMove40), (target144, maskMove61), (target152, maskMove41), (target154, maskMove79), (target155, maskMove42), (target157, maskMove62), (target159, maskMove43), (target161, maskMove72), (target165, maskMove44), (target169, maskMove63), (target173, maskMove45), (target163, maskMove77), (target171, maskMove46), (target167, maskMove64), (target175, maskMove47), (target177, maskMove73), (target179, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (441555) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove0), (target6, maskMove81), (target8, maskMove82), (target20, maskMove83), (target24, maskMove84), (target21, maskMove85), (target25, maskMove86), (target35, maskMove87), (target37, maskMove88), (target28, maskMove2), (target33, maskMove4), (target43, maskMove6), (target51, maskMove8), (target45, maskMove10), (target53, maskMove12), (target57, maskMove14), (target61, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1199749) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target18, maskMove89), (target21, maskMove85), (target23, maskMove90), (target25, maskMove86), (target30, maskMove91), (target35, maskMove87), (target36, maskMove92), (target37, maskMove88), (target41, maskMove93), (target45, maskMove10), (target49, maskMove94), (target53, maskMove12), (target55, maskMove13), (target57, maskMove14), (target59, maskMove15), (target61, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (16229) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target7, maskMove95), (target8, maskMove82), (target22, maskMove96), (target24, maskMove84), (target23, maskMove90), (target25, maskMove86), (target36, maskMove92), (target37, maskMove88), (target31, maskMove3), (target33, maskMove4), (target47, maskMove7), (target51, maskMove8), (target49, maskMove94), (target53, maskMove12), (target59, maskMove15), (target61, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (3593045) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target9, maskMove97), (target20, maskMove83), (target22, maskMove96), (target24, maskMove84), (target30, maskMove91), (target35, maskMove87), (target36, maskMove92), (target37, maskMove88), (target39, maskMove5), (target43, maskMove6), (target47, maskMove7), (target51, maskMove8), (target55, maskMove13), (target57, maskMove14), (target59, maskMove15), (target61, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-10657629) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target26, maskMove1), (target28, maskMove2), (target31, maskMove3), (target33, maskMove4), (target39, maskMove5), (target43, maskMove6), (target47, maskMove7), (target51, maskMove8), (target41, maskMove93), (target45, maskMove10), (target49, maskMove94), (target53, maskMove12), (target55, maskMove13), (target57, maskMove14), (target59, maskMove15), (target61, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (52533) 8388608, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove17), (target63, maskMove18), (target71, maskMove19), (target73, maskMove20), (target87, maskMove21), (target77, maskMove22), (target89, maskMove23), (target101, maskMove24), (target113, maskMove25), (target83, maskMove26), (target109, maskMove27), (target95, maskMove28), (target119, maskMove29), (target131, maskMove30), (target135, maskMove31), (target143, maskMove32), (target151, maskMove33), (target107, maskMove34), (target111, maskMove35), (target126, maskMove36), (target137, maskMove37), (target117, maskMove38), (target121, maskMove39), (target149, maskMove40), (target153, maskMove41), (target156, maskMove42), (target160, maskMove43), (target166, maskMove44), (target174, maskMove45), (target172, maskMove46), (target176, maskMove47), (target180, maskMove48), (target184, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3870229) 67108864, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, maskMove17), (target65, maskMove50), (target71, maskMove19), (target79, maskMove51), (target87, maskMove21), (target75, maskMove52), (target89, maskMove23), (target103, maskMove53), (target113, maskMove25), (target105, maskMove54), (target109, maskMove27), (target115, maskMove55), (target119, maskMove29), (target129, maskMove56), (target135, maskMove31), (target147, maskMove57), (target151, maskMove33), (target85, maskMove58), (target111, maskMove35), (target133, maskMove98), (target137, maskMove37), (target97, maskMove60), (target121, maskMove39), (target145, maskMove61), (target153, maskMove41), (target158, maskMove62), (target160, maskMove43), (target170, maskMove63), (target174, maskMove45), (target168, maskMove99), (target176, maskMove47), (target182, maskMove65), (target184, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-11817939) 67108864, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, maskMove17), (target69, maskMove66), (target73, maskMove20), (target79, maskMove51), (target87, maskMove21), (target99, maskMove67), (target101, maskMove24), (target103, maskMove53), (target113, maskMove25), (target91, maskMove68), (target95, maskMove28), (target115, maskMove55), (target119, maskMove29), (target139, maskMove69), (target143, maskMove32), (target147, maskMove57), (target151, maskMove33), (target124, maskMove70), (target126, maskMove36), (target133, maskMove98), (target137, maskMove37), (target141, maskMove71), (target149, maskMove40), (target145, maskMove61), (target153, maskMove41), (target162, maskMove72), (target166, maskMove44), (target170, maskMove63), (target174, maskMove45), (target178, maskMove73), (target180, maskMove48), (target182, maskMove65), (target184, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-891927) 16777216, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove17), (target67, maskMove74), (target77, maskMove22), (target75, maskMove52), (target89, maskMove23), (target99, maskMove67), (target101, maskMove24), (target103, maskMove53), (target113, maskMove25), (target123, maskMove75), (target131, maskMove30), (target129, maskMove56), (target135, maskMove31), (target139, maskMove69), (target143, maskMove32), (target147, maskMove57), (target151, maskMove33), (target93, maskMove76), (target117, maskMove38), (target97, maskMove60), (target121, maskMove39), (target141, maskMove71), (target149, maskMove40), (target145, maskMove61), (target153, maskMove41), (target164, maskMove100), (target172, maskMove46), (target168, maskMove99), (target176, maskMove47), (target178, maskMove73), (target180, maskMove48), (target182, maskMove65), (target184, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04752
