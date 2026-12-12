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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows05664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8876
  destination := 700
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[5, 4, 2, 1, 0, 3], #[4, 3, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove114 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove115 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove116 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove117 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove118 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove119 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove120 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove121 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove122 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove123 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove124 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove125 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove126 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove127 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove128 : CheckedMaskMove where
  level := 5
  source := 675196
  destination := 44025
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1723772
  destination := 44863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove145 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove146 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove147 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove148 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove149 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove150 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove151 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove152 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove154 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove155 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove156 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove157 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove158 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove159 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove160 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove161 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove162 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove163 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove164 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove165 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove167 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove168 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove169 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove170 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove171 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove172 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys63.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, ⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, ⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, ⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, ⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys220.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys695.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys700.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys923.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys927.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys956.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys957.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1919.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (7071 : ActiveMask 4) ReplayCompact.Counts6.actions143 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (2423 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (2423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (2428 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (2428 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (2547 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (2547 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (2923 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (2923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (2924 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (2924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (2927 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (2939 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (2939 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (2940 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (2940 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (6823 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (6823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (6825 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (6825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (6830 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (6830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (6831 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (6841 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (6841 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (6845 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (6845 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (6891 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (6891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (6893 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (6893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (6895 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (6895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (6904 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (6904 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (6908 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (6908 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (7087 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (7087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (7090 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (7090 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (7093 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (7093 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (7094 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (7101 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (7101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (39526 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (39526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (39527 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (39527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (39535 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (39535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (39539 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (39539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (39540 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (39540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (39542 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (39543 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (39548 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (39548 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (39659 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (39659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (39667 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (39667 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (39671 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (39671 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (39672 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (39672 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (41955 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (41955 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (41959 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (41959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (42108 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (42108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (42218 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (42218 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (42219 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (42219 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (42232 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (42232 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (43821 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (43821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (43823 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (43879 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (43879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (43887 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (43887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (43894 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (43894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (43895 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (44007 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (44007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (44024 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (44024 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (44280 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (44280 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (44281 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (44281 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (44340 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (44340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (44404 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (44404 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def keys97 : List PatternKey := [⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK97 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys97 = true := by
  decide +kernel

def targetPart97 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys97, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK97⟩

def keys98 : List PatternKey := [⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK98 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys98 = true := by
  decide +kernel

def targetPart98 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys98, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK98⟩

def keys99 : List PatternKey := [⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK99 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys99 = true := by
  decide +kernel

def targetPart99 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys99, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK99⟩

def keys100 : List PatternKey := [⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK100 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys100 = true := by
  decide +kernel

def targetPart100 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys100, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK100⟩

def keys101 : List PatternKey := [⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK101 : sharedTargetsOK_seven (44534 : ActiveMask 5) keys101 = true := by
  decide +kernel

def targetPart101 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys101, sharedTargetsOK_seven_sound (44534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK101⟩

def keys102 : List PatternKey := [⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK102 : sharedTargetsOK_seven (44535 : ActiveMask 5) keys102 = true := by
  decide +kernel

def targetPart102 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys102, sharedTargetsOK_seven_sound (44535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK102⟩

def keys103 : List PatternKey := [⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK103 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys103 = true := by
  decide +kernel

def targetPart103 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys103, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK103⟩

def keys104 : List PatternKey := [⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK104 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys104 = true := by
  decide +kernel

def targetPart104 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys104, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK104⟩

def keys105 : List PatternKey := [⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK105 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys105 = true := by
  decide +kernel

def targetPart105 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys105, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK105⟩

def keys106 : List PatternKey := [⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK106 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys106 = true := by
  decide +kernel

def targetPart106 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys106, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK106⟩

def keys107 : List PatternKey := [⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK107 : sharedTargetsOK_seven (44540 : ActiveMask 5) keys107 = true := by
  decide +kernel

def targetPart107 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys107, sharedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK107⟩

def keys108 : List PatternKey := [⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK108 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys108 = true := by
  decide +kernel

def targetPart108 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys108, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK108⟩

def keys109 : List PatternKey := [⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK109 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys109 = true := by
  decide +kernel

def targetPart109 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys109, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK109⟩

def keys110 : List PatternKey := [⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK110 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys110 = true := by
  decide +kernel

def targetPart110 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys110, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK110⟩

def keys111 : List PatternKey := [⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK111 : sharedTargetsOK_seven (44856 : ActiveMask 5) keys111 = true := by
  decide +kernel

def targetPart111 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys111, sharedTargetsOK_seven_sound (44856 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK111⟩

def keys112 : List PatternKey := [⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK112 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys112 = true := by
  decide +kernel

def targetPart112 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys112, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK112⟩

def keys113 : List PatternKey := [⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK113 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys113 = true := by
  decide +kernel

def targetPart113 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys113, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK113⟩

def keys114 : List PatternKey := [⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK114 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys114 = true := by
  decide +kernel

def targetPart114 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys114, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK114⟩

def keys115 : List PatternKey := [⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK115 : sharedTargetsOK_seven (44862 : ActiveMask 5) keys115 = true := by
  decide +kernel

def targetPart115 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys115, sharedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK115⟩

def keys116 : List PatternKey := [⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK116 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys116 = true := by
  decide +kernel

def targetPart116 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys116, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK116⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[2]? = some ⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[1]? = some ⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[2]? = some ⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[1]? = some ⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[1]? = some ⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[2]? = some ⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart97.property _
    (List.mem_of_getElem? (show keys97[0]? = some ⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart97.property _
    (List.mem_of_getElem? (show keys97[1]? = some ⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart98.property _
    (List.mem_of_getElem? (show keys98[0]? = some ⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart98.property _
    (List.mem_of_getElem? (show keys98[1]? = some ⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart99.property _
    (List.mem_of_getElem? (show keys99[0]? = some ⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart100.property _
    (List.mem_of_getElem? (show keys100[0]? = some ⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart101.property _
    (List.mem_of_getElem? (show keys101[0]? = some ⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart102.property _
    (List.mem_of_getElem? (show keys102[0]? = some ⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart103.property _
    (List.mem_of_getElem? (show keys103[0]? = some ⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart103.property _
    (List.mem_of_getElem? (show keys103[1]? = some ⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart103.property _
    (List.mem_of_getElem? (show keys103[2]? = some ⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart104.property _
    (List.mem_of_getElem? (show keys104[0]? = some ⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart104.property _
    (List.mem_of_getElem? (show keys104[1]? = some ⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart104.property _
    (List.mem_of_getElem? (show keys104[2]? = some ⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart105.property _
    (List.mem_of_getElem? (show keys105[0]? = some ⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart106.property _
    (List.mem_of_getElem? (show keys106[0]? = some ⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart107.property _
    (List.mem_of_getElem? (show keys107[0]? = some ⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart108.property _
    (List.mem_of_getElem? (show keys108[0]? = some ⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart109.property _
    (List.mem_of_getElem? (show keys109[0]? = some ⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart110.property _
    (List.mem_of_getElem? (show keys110[0]? = some ⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart111.property _
    (List.mem_of_getElem? (show keys111[0]? = some ⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart112.property _
    (List.mem_of_getElem? (show keys112[0]? = some ⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[0]? = some ⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[1]? = some ⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart114.property _
    (List.mem_of_getElem? (show keys114[0]? = some ⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart114.property _
    (List.mem_of_getElem? (show keys114[1]? = some ⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart115.property _
    (List.mem_of_getElem? (show keys115[0]? = some ⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart116.property _
    (List.mem_of_getElem? (show keys116[0]? = some ⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-497619) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target19, maskMove1), (target20, maskMove2), (target26, maskMove3), (target27, maskMove4), (target33, maskMove5), (target35, maskMove6), (target42, maskMove7), (target44, maskMove8), (target34, maskMove9), (target36, maskMove10), (target43, maskMove11), (target45, maskMove12), (target46, maskMove13), (target47, maskMove14), (target48, maskMove15), (target49, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-65219) 8388608, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove17), (target61, maskMove18), (target67, maskMove19), (target68, maskMove20), (target80, maskMove21), (target74, maskMove22), (target83, maskMove23), (target92, maskMove24), (target101, maskMove25), (target77, maskMove26), (target97, maskMove27), (target89, maskMove28), (target103, maskMove29), (target120, maskMove30), (target123, maskMove31), (target131, maskMove32), (target136, maskMove33), (target108, maskMove34), (target109, maskMove35), (target113, maskMove36), (target132, maskMove37), (target133, maskMove38), (target134, maskMove39), (target153, maskMove40), (target161, maskMove41), (target145, maskMove42), (target155, maskMove43), (target151, maskMove44), (target163, maskMove45), (target169, maskMove46), (target171, maskMove47), (target173, maskMove48), (target175, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-366299) 33554432, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove17), (target63, maskMove50), (target67, maskMove19), (target78, maskMove51), (target80, maskMove21), (target79, maskMove52), (target83, maskMove23), (target100, maskMove53), (target101, maskMove25), (target93, maskMove54), (target97, maskMove27), (target102, maskMove55), (target103, maskMove29), (target122, maskMove56), (target123, maskMove31), (target135, maskMove57), (target136, maskMove33), (target96, maskMove58), (target109, maskMove35), (target121, maskMove59), (target132, maskMove37), (target127, maskMove60), (target134, maskMove39), (target160, maskMove61), (target161, maskMove41), (target154, maskMove62), (target155, maskMove43), (target162, maskMove63), (target163, maskMove45), (target170, maskMove64), (target171, maskMove47), (target174, maskMove65), (target175, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (4055) 524288, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove17), (target64, maskMove66), (target68, maskMove20), (target78, maskMove51), (target80, maskMove21), (target91, maskMove67), (target92, maskMove24), (target100, maskMove53), (target101, maskMove25), (target86, maskMove68), (target89, maskMove28), (target102, maskMove55), (target103, maskMove29), (target130, maskMove69), (target131, maskMove32), (target135, maskMove57), (target136, maskMove33), (target112, maskMove70), (target113, maskMove36), (target121, maskMove59), (target132, maskMove37), (target152, maskMove71), (target153, maskMove40), (target160, maskMove61), (target161, maskMove41), (target150, maskMove72), (target151, maskMove44), (target162, maskMove63), (target163, maskMove45), (target172, maskMove73), (target173, maskMove48), (target174, maskMove65), (target175, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-26837) 16777216, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove17), (target71, maskMove74), (target74, maskMove22), (target79, maskMove52), (target83, maskMove23), (target91, maskMove67), (target92, maskMove24), (target100, maskMove53), (target101, maskMove25), (target119, maskMove75), (target120, maskMove30), (target122, maskMove56), (target123, maskMove31), (target130, maskMove69), (target131, maskMove32), (target135, maskMove57), (target136, maskMove33), (target124, maskMove76), (target133, maskMove38), (target127, maskMove60), (target134, maskMove39), (target152, maskMove71), (target153, maskMove40), (target160, maskMove61), (target161, maskMove41), (target166, maskMove77), (target169, maskMove46), (target170, maskMove64), (target171, maskMove47), (target172, maskMove73), (target173, maskMove48), (target174, maskMove65), (target175, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (853773) 67108864, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove17), (target73, maskMove78), (target77, maskMove26), (target93, maskMove54), (target97, maskMove27), (target86, maskMove68), (target89, maskMove28), (target102, maskMove55), (target103, maskMove29), (target119, maskMove75), (target120, maskMove30), (target122, maskMove56), (target123, maskMove31), (target130, maskMove69), (target131, maskMove32), (target135, maskMove57), (target136, maskMove33), (target144, maskMove79), (target145, maskMove42), (target154, maskMove62), (target155, maskMove43), (target150, maskMove72), (target151, maskMove44), (target162, maskMove63), (target163, maskMove45), (target166, maskMove77), (target169, maskMove46), (target170, maskMove64), (target171, maskMove47), (target172, maskMove73), (target173, maskMove48), (target174, maskMove65), (target175, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-458075) 67108864, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove17), (target90, maskMove80), (target108, maskMove34), (target96, maskMove58), (target109, maskMove35), (target112, maskMove70), (target113, maskMove36), (target121, maskMove59), (target132, maskMove37), (target124, maskMove76), (target133, maskMove38), (target127, maskMove60), (target134, maskMove39), (target152, maskMove71), (target153, maskMove40), (target160, maskMove61), (target161, maskMove41), (target144, maskMove79), (target145, maskMove42), (target154, maskMove62), (target155, maskMove43), (target150, maskMove72), (target151, maskMove44), (target162, maskMove63), (target163, maskMove45), (target166, maskMove77), (target169, maskMove46), (target170, maskMove64), (target171, maskMove47), (target172, maskMove73), (target173, maskMove48), (target174, maskMove65), (target175, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-5866697) 67108864, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove81), (target15, maskMove82), (target28, maskMove83), (target22, maskMove84), (target39, maskMove85), (target30, maskMove86), (target50, maskMove87), (target53, maskMove88), (target55, maskMove89), (target24, maskMove90), (target51, maskMove91), (target38, maskMove92), (target56, maskMove93), (target41, maskMove94), (target59, maskMove95), (target58, maskMove96), (target60, maskMove97)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (1513527) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove81), (target16, maskMove98), (target21, maskMove99), (target31, maskMove100), (target37, maskMove101), (target22, maskMove84), (target39, maskMove85), (target53, maskMove88), (target55, maskMove89), (target32, maskMove102), (target52, maskMove103), (target54, maskMove104), (target57, maskMove105), (target38, maskMove92), (target56, maskMove93), (target58, maskMove96), (target60, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (5826033) 67108864, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove81), (target18, maskMove106), (target29, maskMove107), (target32, maskMove102), (target52, maskMove103), (target25, maskMove108), (target40, maskMove109), (target54, maskMove104), (target57, maskMove105), (target24, maskMove90), (target51, maskMove91), (target38, maskMove92), (target56, maskMove93), (target41, maskMove94), (target59, maskMove95), (target58, maskMove96), (target60, maskMove97)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-3942811) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove81), (target12, maskMove110), (target21, maskMove99), (target23, maskMove111), (target37, maskMove101), (target28, maskMove83), (target39, maskMove85), (target50, maskMove87), (target55, maskMove89), (target29, maskMove107), (target52, maskMove103), (target40, maskMove109), (target57, maskMove105), (target51, maskMove91), (target56, maskMove93), (target59, maskMove95), (target60, maskMove97)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-3761) 8388608, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove81), (target17, maskMove112), (target23, maskMove111), (target31, maskMove100), (target37, maskMove101), (target30, maskMove86), (target50, maskMove87), (target53, maskMove88), (target55, maskMove89), (target25, maskMove108), (target40, maskMove109), (target54, maskMove104), (target57, maskMove105), (target41, maskMove94), (target59, maskMove95), (target58, maskMove96), (target60, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-278799) 8388608, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove110), (target62, maskMove113), (target69, maskMove114), (target70, maskMove115), (target82, maskMove116), (target75, maskMove117), (target87, maskMove118), (target98, maskMove119), (target106, maskMove120), (target76, maskMove121), (target99, maskMove122), (target88, maskMove123), (target107, maskMove124), (target118, maskMove125), (target128, maskMove126), (target129, maskMove127), (target138, maskMove128), (target110, maskMove129), (target116, maskMove130), (target117, maskMove131), (target140, maskMove132), (target142, maskMove133), (target148, maskMove134), (target158, maskMove135), (target167, maskMove136), (target143, maskMove137), (target159, maskMove138), (target149, maskMove139), (target168, maskMove140), (target177, maskMove141), (target180, maskMove142), (target181, maskMove143), (target183, maskMove144)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-958899) 67108864, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove110), (target65, maskMove145), (target69, maskMove114), (target81, maskMove146), (target82, maskMove116), (target84, maskMove147), (target87, maskMove118), (target104, maskMove148), (target106, maskMove120), (target95, maskMove149), (target99, maskMove122), (target105, maskMove150), (target107, maskMove124), (target125, maskMove151), (target128, maskMove126), (target137, maskMove152), (target138, maskMove128), (target114, maskMove153), (target116, maskMove130), (target139, maskMove154), (target140, maskMove132), (target146, maskMove155), (target148, maskMove134), (target164, maskMove156), (target167, maskMove136), (target157, maskMove157), (target159, maskMove138), (target165, maskMove158), (target168, maskMove140), (target178, maskMove159), (target180, maskMove142), (target182, maskMove160), (target183, maskMove144)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1601975) 33554432, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove110), (target66, maskMove161), (target70, maskMove115), (target81, maskMove146), (target82, maskMove116), (target94, maskMove162), (target98, maskMove119), (target104, maskMove148), (target106, maskMove120), (target85, maskMove163), (target88, maskMove123), (target105, maskMove150), (target107, maskMove124), (target126, maskMove164), (target129, maskMove127), (target137, maskMove152), (target138, maskMove128), (target115, maskMove165), (target117, maskMove131), (target139, maskMove154), (target140, maskMove132), (target156, maskMove166), (target158, maskMove135), (target164, maskMove156), (target167, maskMove136), (target147, maskMove167), (target149, maskMove139), (target165, maskMove158), (target168, maskMove140), (target179, maskMove168), (target181, maskMove143), (target182, maskMove160), (target183, maskMove144)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3578971) 67108864, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove110), (target72, maskMove169), (target75, maskMove117), (target84, maskMove147), (target87, maskMove118), (target94, maskMove162), (target98, maskMove119), (target104, maskMove148), (target106, maskMove120), (target111, maskMove170), (target118, maskMove125), (target125, maskMove151), (target128, maskMove126), (target126, maskMove164), (target129, maskMove127), (target137, maskMove152), (target138, maskMove128), (target141, maskMove171), (target142, maskMove133), (target146, maskMove155), (target148, maskMove134), (target156, maskMove166), (target158, maskMove135), (target164, maskMove156), (target167, maskMove136), (target176, maskMove172), (target177, maskMove141), (target178, maskMove159), (target180, maskMove142), (target179, maskMove168), (target181, maskMove143), (target182, maskMove160), (target183, maskMove144)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05664
