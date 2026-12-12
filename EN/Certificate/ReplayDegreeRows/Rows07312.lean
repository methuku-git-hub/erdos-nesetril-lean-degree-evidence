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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows07312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove115 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove116 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove117 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove118 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove119 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove120 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove121 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove122 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove123 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove124 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove125 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove126 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove127 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove128 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove129 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove130 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove131 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove132 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove133 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove134 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove135 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove136 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove137 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove147 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove148 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove149 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove152 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove154 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove155 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove156 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove157 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove158 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove159 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove160 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove161 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove162 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove163 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove164 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove165 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove167 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove168 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove169 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove170 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove171 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove172 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove173 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove174 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove175 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove176 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove177 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys18 : List PatternKey := [⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (7071 : ActiveMask 4) ReplayCompact.Counts6.actions143 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (7100 : ActiveMask 4) ReplayCompact.Counts6.actions144 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (2554 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (2554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (2555 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (2555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (2926 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (2927 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (3067 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (3067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (6827 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (6891 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (6891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (6892 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (6892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (6907 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (6908 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (6908 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (6909 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (7154 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (7154 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (7155 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (7155 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (7159 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (7159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (7164 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (7164 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (39525 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (39525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (39541 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (39543 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (39667 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (39667 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (39926 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (39926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (39927 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (39927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (41958 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (41958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (41959 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (41959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (41966 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (41966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (42220 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (42220 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (42422 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (42422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (42486 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (42486 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (42487 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (42487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (43879 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (43879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (43887 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (43887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (43900 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (43901 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (44024 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (44024 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (44026 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (44403 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (44403 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def keys97 : List PatternKey := [⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK97 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys97 = true := by
  decide +kernel

def targetPart97 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys97, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK97⟩

def keys98 : List PatternKey := [⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK98 : sharedTargetsOK_seven (44474 : ActiveMask 5) keys98 = true := by
  decide +kernel

def targetPart98 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys98, sharedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK98⟩

def keys99 : List PatternKey := [⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK99 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys99 = true := by
  decide +kernel

def targetPart99 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys99, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK99⟩

def keys100 : List PatternKey := [⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK100 : sharedTargetsOK_seven (44534 : ActiveMask 5) keys100 = true := by
  decide +kernel

def targetPart100 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys100, sharedTargetsOK_seven_sound (44534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK100⟩

def keys101 : List PatternKey := [⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK101 : sharedTargetsOK_seven (44535 : ActiveMask 5) keys101 = true := by
  decide +kernel

def targetPart101 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys101, sharedTargetsOK_seven_sound (44535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK101⟩

def keys102 : List PatternKey := [⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK102 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys102 = true := by
  decide +kernel

def targetPart102 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys102, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK102⟩

def keys103 : List PatternKey := [⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK103 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys103 = true := by
  decide +kernel

def targetPart103 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys103, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK103⟩

def keys104 : List PatternKey := [⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK104 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys104 = true := by
  decide +kernel

def targetPart104 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys104, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK104⟩

def keys105 : List PatternKey := [⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK105 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys105 = true := by
  decide +kernel

def targetPart105 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys105, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK105⟩

def keys106 : List PatternKey := [⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK106 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys106 = true := by
  decide +kernel

def targetPart106 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys106, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK106⟩

def keys107 : List PatternKey := [⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK107 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys107 = true := by
  decide +kernel

def targetPart107 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys107, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK107⟩

def keys108 : List PatternKey := [⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK108 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys108 = true := by
  decide +kernel

def targetPart108 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys108, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK108⟩

def keys109 : List PatternKey := [⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK109 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys109 = true := by
  decide +kernel

def targetPart109 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys109, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK109⟩

def keys110 : List PatternKey := [⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK110 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys110 = true := by
  decide +kernel

def targetPart110 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys110, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK110⟩

def keys111 : List PatternKey := [⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK111 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys111 = true := by
  decide +kernel

def targetPart111 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys111, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK111⟩

def keys112 : List PatternKey := [⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK112 : sharedTargetsOK_seven (48564 : ActiveMask 5) keys112 = true := by
  decide +kernel

def targetPart112 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys112, sharedTargetsOK_seven_sound (48564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK112⟩

def keys113 : List PatternKey := [⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK113 : sharedTargetsOK_seven (48565 : ActiveMask 5) keys113 = true := by
  decide +kernel

def targetPart113 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys113, sharedTargetsOK_seven_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK113⟩

def keys114 : List PatternKey := [⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK114 : sharedTargetsOK_seven (48567 : ActiveMask 5) keys114 = true := by
  decide +kernel

def targetPart114 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys114, sharedTargetsOK_seven_sound (48567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK114⟩

def keys115 : List PatternKey := [⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK115 : sharedTargetsOK_seven (48628 : ActiveMask 5) keys115 = true := by
  decide +kernel

def targetPart115 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys115, sharedTargetsOK_seven_sound (48628 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK115⟩

def keys116 : List PatternKey := [⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK116 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys116 = true := by
  decide +kernel

def targetPart116 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys116, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK116⟩

def keys117 : List PatternKey := [⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK117 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys117 = true := by
  decide +kernel

def targetPart117 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys117, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK117⟩

def keys118 : List PatternKey := [⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK118 : sharedTargetsOK_seven (48692 : ActiveMask 5) keys118 = true := by
  decide +kernel

def targetPart118 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys118, sharedTargetsOK_seven_sound (48692 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK118⟩

def keys119 : List PatternKey := [⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK119 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys119 = true := by
  decide +kernel

def targetPart119 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys119, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK119⟩

def keys120 : List PatternKey := [⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK120 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys120 = true := by
  decide +kernel

def targetPart120 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys120, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK120⟩

def keys121 : List PatternKey := [⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK121 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys121 = true := by
  decide +kernel

def targetPart121 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys121, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK121⟩

def keys122 : List PatternKey := [⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK122 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys122 = true := by
  decide +kernel

def targetPart122 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys122, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK122⟩

def keys123 : List PatternKey := [⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK123 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys123 = true := by
  decide +kernel

def targetPart123 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys123, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK123⟩

def keys124 : List PatternKey := [⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK124 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys124 = true := by
  decide +kernel

def targetPart124 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys124, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK124⟩

def keys125 : List PatternKey := [⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK125 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys125 = true := by
  decide +kernel

def targetPart125 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys125, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK125⟩

def keys126 : List PatternKey := [⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK126 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys126 = true := by
  decide +kernel

def targetPart126 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys126, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK126⟩

def keys127 : List PatternKey := [⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK127 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys127 = true := by
  decide +kernel

def targetPart127 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys127, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK127⟩

def keys128 : List PatternKey := [⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK128 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys128 = true := by
  decide +kernel

def targetPart128 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys128, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK128⟩

def keys129 : List PatternKey := [⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK129 : sharedTargetsOK_seven (48824 : ActiveMask 5) keys129 = true := by
  decide +kernel

def targetPart129 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys129, sharedTargetsOK_seven_sound (48824 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK129⟩

def keys130 : List PatternKey := [⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK130 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys130 = true := by
  decide +kernel

def targetPart130 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys130, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK130⟩

def keys131 : List PatternKey := [⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK131 : sharedTargetsOK_seven (48826 : ActiveMask 5) keys131 = true := by
  decide +kernel

def targetPart131 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys131, sharedTargetsOK_seven_sound (48826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK131⟩

def keys132 : List PatternKey := [⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK132 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys132 = true := by
  decide +kernel

def targetPart132 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys132, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK132⟩

def keys133 : List PatternKey := [⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK133 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys133 = true := by
  decide +kernel

def targetPart133 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys133, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK133⟩

def keys134 : List PatternKey := [⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK134 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys134 = true := by
  decide +kernel

def targetPart134 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys134, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK134⟩

def keys135 : List PatternKey := [⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK135 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys135 = true := by
  decide +kernel

def targetPart135 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys135, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK135⟩

def keys136 : List PatternKey := [⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK136 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys136 = true := by
  decide +kernel

def targetPart136 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys136, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK136⟩

def keys137 : List PatternKey := [⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK137 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys137 = true := by
  decide +kernel

def targetPart137 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys137, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK137⟩

def keys138 : List PatternKey := [⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK138 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys138 = true := by
  decide +kernel

def targetPart138 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys138, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK138⟩

def keys139 : List PatternKey := [⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK139 : sharedTargetsOK_seven (48890 : ActiveMask 5) keys139 = true := by
  decide +kernel

def targetPart139 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys139, sharedTargetsOK_seven_sound (48890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK139⟩

def keys140 : List PatternKey := [⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK140 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys140 = true := by
  decide +kernel

def targetPart140 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys140, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK140⟩

def keys141 : List PatternKey := [⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK141 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys141 = true := by
  decide +kernel

def targetPart141 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys141, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK141⟩

def keys142 : List PatternKey := [⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK142 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys142 = true := by
  decide +kernel

def targetPart142 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys142, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK142⟩

def keys143 : List PatternKey := [⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK143 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys143 = true := by
  decide +kernel

def targetPart143 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys143, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK143⟩

def keys144 : List PatternKey := [⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK144 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys144 = true := by
  decide +kernel

def targetPart144 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys144, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK144⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[169]? = some ⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[173]? = some ⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[11]? = some ⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[12]? = some ⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[13]? = some ⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[14]? = some ⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[19]? = some ⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[5]? = some ⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[156]? = some ⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[190]? = some ⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[191]? = some ⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[192]? = some ⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[193]? = some ⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[194]? = some ⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[195]? = some ⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[4]? = some ⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[5]? = some ⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[6]? = some ⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[186]? = some ⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[39]? = some ⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[4]? = some ⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[47]? = some ⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[2]? = some ⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[151]? = some ⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[185]? = some ⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[123]? = some ⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[2]? = some ⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[186]? = some ⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[5]? = some ⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[63]? = some ⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[4]? = some ⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[79]? = some ⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[103]? = some ⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[6]? = some ⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[170]? = some ⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[248]? = some ⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[5]? = some ⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[1]? = some ⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[172]? = some ⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[4]? = some ⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[87]? = some ⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart97.property _
    (List.mem_of_getElem? (show keys97[0]? = some ⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart98.property _
    (List.mem_of_getElem? (show keys98[0]? = some ⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart99.property _
    (List.mem_of_getElem? (show keys99[0]? = some ⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart100.property _
    (List.mem_of_getElem? (show keys100[0]? = some ⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart101.property _
    (List.mem_of_getElem? (show keys101[0]? = some ⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart102.property _
    (List.mem_of_getElem? (show keys102[0]? = some ⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart103.property _
    (List.mem_of_getElem? (show keys103[0]? = some ⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart104.property _
    (List.mem_of_getElem? (show keys104[0]? = some ⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart105.property _
    (List.mem_of_getElem? (show keys105[0]? = some ⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart106.property _
    (List.mem_of_getElem? (show keys106[0]? = some ⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart107.property _
    (List.mem_of_getElem? (show keys107[0]? = some ⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart107.property _
    (List.mem_of_getElem? (show keys107[1]? = some ⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart108.property _
    (List.mem_of_getElem? (show keys108[0]? = some ⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart109.property _
    (List.mem_of_getElem? (show keys109[0]? = some ⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart110.property _
    (List.mem_of_getElem? (show keys110[0]? = some ⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart110.property _
    (List.mem_of_getElem? (show keys110[1]? = some ⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart111.property _
    (List.mem_of_getElem? (show keys111[0]? = some ⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart112.property _
    (List.mem_of_getElem? (show keys112[0]? = some ⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[0]? = some ⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[1]? = some ⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart114.property _
    (List.mem_of_getElem? (show keys114[0]? = some ⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart115.property _
    (List.mem_of_getElem? (show keys115[0]? = some ⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart116.property _
    (List.mem_of_getElem? (show keys116[0]? = some ⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart116.property _
    (List.mem_of_getElem? (show keys116[1]? = some ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart117.property _
    (List.mem_of_getElem? (show keys117[0]? = some ⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart118.property _
    (List.mem_of_getElem? (show keys118[0]? = some ⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart119.property _
    (List.mem_of_getElem? (show keys119[0]? = some ⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart120.property _
    (List.mem_of_getElem? (show keys120[0]? = some ⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart121.property _
    (List.mem_of_getElem? (show keys121[0]? = some ⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart122.property _
    (List.mem_of_getElem? (show keys122[0]? = some ⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart123.property _
    (List.mem_of_getElem? (show keys123[0]? = some ⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart124.property _
    (List.mem_of_getElem? (show keys124[0]? = some ⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart125.property _
    (List.mem_of_getElem? (show keys125[0]? = some ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart126.property _
    (List.mem_of_getElem? (show keys126[0]? = some ⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart127.property _
    (List.mem_of_getElem? (show keys127[0]? = some ⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart127.property _
    (List.mem_of_getElem? (show keys127[1]? = some ⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart128.property _
    (List.mem_of_getElem? (show keys128[0]? = some ⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart128.property _
    (List.mem_of_getElem? (show keys128[1]? = some ⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart129.property _
    (List.mem_of_getElem? (show keys129[0]? = some ⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart130.property _
    (List.mem_of_getElem? (show keys130[0]? = some ⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart131.property _
    (List.mem_of_getElem? (show keys131[0]? = some ⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart132.property _
    (List.mem_of_getElem? (show keys132[0]? = some ⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart132.property _
    (List.mem_of_getElem? (show keys132[1]? = some ⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart133.property _
    (List.mem_of_getElem? (show keys133[0]? = some ⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart134.property _
    (List.mem_of_getElem? (show keys134[0]? = some ⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart135.property _
    (List.mem_of_getElem? (show keys135[0]? = some ⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart136.property _
    (List.mem_of_getElem? (show keys136[0]? = some ⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart137.property _
    (List.mem_of_getElem? (show keys137[0]? = some ⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart138.property _
    (List.mem_of_getElem? (show keys138[0]? = some ⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart139.property _
    (List.mem_of_getElem? (show keys139[0]? = some ⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart140.property _
    (List.mem_of_getElem? (show keys140[0]? = some ⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart141.property _
    (List.mem_of_getElem? (show keys141[0]? = some ⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart142.property _
    (List.mem_of_getElem? (show keys142[0]? = some ⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart143.property _
    (List.mem_of_getElem? (show keys143[0]? = some ⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart144.property _
    (List.mem_of_getElem? (show keys144[0]? = some ⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-516815) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target22, maskMove1), (target26, maskMove2), (target27, maskMove3), (target46, maskMove4), (target31, maskMove5), (target37, maskMove6), (target49, maskMove7), (target55, maskMove8), (target32, maskMove9), (target51, maskMove10), (target38, maskMove11), (target56, maskMove12), (target60, maskMove13), (target62, maskMove14), (target64, maskMove15), (target67, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2642385) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target8, maskMove17), (target19, maskMove18), (target25, maskMove19), (target34, maskMove20), (target41, maskMove21), (target44, maskMove22), (target45, maskMove23), (target54, maskMove24), (target31, maskMove5), (target37, maskMove6), (target49, maskMove7), (target55, maskMove8), (target60, maskMove13), (target62, maskMove14), (target64, maskMove15), (target67, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-153955) 8388608, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove25), (target70, maskMove26), (target74, maskMove27), (target79, maskMove28), (target87, maskMove29), (target81, maskMove30), (target89, maskMove31), (target96, maskMove32), (target100, maskMove33), (target92, maskMove34), (target104, maskMove35), (target115, maskMove36), (target122, maskMove37), (target118, maskMove38), (target126, maskMove39), (target145, maskMove40), (target149, maskMove41), (target110, maskMove42), (target112, maskMove43), (target132, maskMove44), (target137, maskMove45), (target135, maskMove46), (target141, maskMove47), (target153, maskMove48), (target157, maskMove49), (target160, maskMove50), (target163, maskMove51), (target167, maskMove52), (target171, maskMove53), (target173, maskMove54), (target176, maskMove55), (target178, maskMove56), (target180, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1016661) 67108864, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove25), (target72, maskMove58), (target74, maskMove27), (target83, maskMove59), (target87, maskMove29), (target85, maskMove60), (target89, maskMove31), (target98, maskMove61), (target100, maskMove33), (target102, maskMove62), (target104, maskMove35), (target120, maskMove63), (target122, maskMove37), (target124, maskMove64), (target126, maskMove39), (target147, maskMove65), (target149, maskMove41), (target108, maskMove66), (target112, maskMove43), (target130, maskMove67), (target137, maskMove45), (target139, maskMove68), (target141, maskMove47), (target155, maskMove69), (target157, maskMove49), (target162, maskMove70), (target163, maskMove51), (target169, maskMove71), (target171, maskMove53), (target174, maskMove72), (target176, maskMove55), (target179, maskMove73), (target180, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (726693) 67108864, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove25), (target76, maskMove74), (target79, maskMove28), (target83, maskMove59), (target87, maskMove29), (target94, maskMove75), (target96, maskMove32), (target98, maskMove61), (target100, maskMove33), (target107, maskMove76), (target115, maskMove36), (target120, maskMove63), (target122, maskMove37), (target143, maskMove77), (target145, maskMove40), (target147, maskMove65), (target149, maskMove41), (target128, maskMove78), (target132, maskMove44), (target130, maskMove67), (target137, maskMove45), (target151, maskMove79), (target153, maskMove48), (target155, maskMove69), (target157, maskMove49), (target166, maskMove80), (target167, maskMove52), (target169, maskMove71), (target171, maskMove53), (target177, maskMove81), (target178, maskMove56), (target179, maskMove73), (target180, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-456227) 33554432, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove25), (target78, maskMove82), (target81, maskMove30), (target85, maskMove60), (target89, maskMove31), (target94, maskMove75), (target96, maskMove32), (target98, maskMove61), (target100, maskMove33), (target117, maskMove83), (target118, maskMove38), (target124, maskMove64), (target126, maskMove39), (target143, maskMove77), (target145, maskMove40), (target147, maskMove65), (target149, maskMove41), (target134, maskMove84), (target135, maskMove46), (target139, maskMove68), (target141, maskMove47), (target151, maskMove79), (target153, maskMove48), (target155, maskMove69), (target157, maskMove49), (target172, maskMove85), (target173, maskMove54), (target174, maskMove72), (target176, maskMove55), (target177, maskMove81), (target178, maskMove56), (target179, maskMove73), (target180, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2903397) 67108864, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove25), (target91, maskMove86), (target92, maskMove34), (target102, maskMove62), (target104, maskMove35), (target107, maskMove76), (target115, maskMove36), (target120, maskMove63), (target122, maskMove37), (target117, maskMove83), (target118, maskMove38), (target124, maskMove64), (target126, maskMove39), (target143, maskMove77), (target145, maskMove40), (target147, maskMove65), (target149, maskMove41), (target159, maskMove87), (target160, maskMove50), (target162, maskMove70), (target163, maskMove51), (target166, maskMove80), (target167, maskMove52), (target169, maskMove71), (target171, maskMove53), (target172, maskMove85), (target173, maskMove54), (target174, maskMove72), (target176, maskMove55), (target177, maskMove81), (target178, maskMove56), (target179, maskMove73), (target180, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (193245) 16777216, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove25), (target106, maskMove88), (target110, maskMove42), (target108, maskMove66), (target112, maskMove43), (target128, maskMove78), (target132, maskMove44), (target130, maskMove67), (target137, maskMove45), (target134, maskMove84), (target135, maskMove46), (target139, maskMove68), (target141, maskMove47), (target151, maskMove79), (target153, maskMove48), (target155, maskMove69), (target157, maskMove49), (target159, maskMove87), (target160, maskMove50), (target162, maskMove70), (target163, maskMove51), (target166, maskMove80), (target167, maskMove52), (target169, maskMove71), (target171, maskMove53), (target172, maskMove85), (target173, maskMove54), (target174, maskMove72), (target176, maskMove55), (target177, maskMove81), (target178, maskMove56), (target179, maskMove73), (target180, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-305637) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove89), (target17, maskMove90), (target20, maskMove91), (target30, maskMove92), (target36, maskMove93), (target33, maskMove94), (target39, maskMove95), (target52, maskMove96), (target57, maskMove97), (target43, maskMove98), (target48, maskMove99), (target53, maskMove100), (target58, maskMove101), (target61, maskMove102), (target65, maskMove103), (target68, maskMove104), (target69, maskMove105)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-115389) 16777216, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove89), (target7, maskMove106), (target20, maskMove91), (target21, maskMove107), (target36, maskMove93), (target28, maskMove108), (target39, maskMove95), (target47, maskMove109), (target57, maskMove97), (target29, maskMove110), (target48, maskMove99), (target40, maskMove111), (target58, maskMove101), (target59, maskMove112), (target65, maskMove103), (target66, maskMove113), (target69, maskMove105)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-269489) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove89), (target18, maskMove114), (target21, maskMove107), (target30, maskMove92), (target36, maskMove93), (target42, maskMove115), (target47, maskMove109), (target52, maskMove96), (target57, maskMove97), (target35, maskMove116), (target40, maskMove111), (target53, maskMove100), (target58, maskMove101), (target63, maskMove117), (target66, maskMove113), (target68, maskMove104), (target69, maskMove105)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-534621) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove89), (target23, maskMove118), (target28, maskMove108), (target33, maskMove94), (target39, maskMove95), (target42, maskMove115), (target47, maskMove109), (target52, maskMove96), (target57, maskMove97), (target50, maskMove119), (target59, maskMove112), (target61, maskMove102), (target65, maskMove103), (target63, maskMove117), (target66, maskMove113), (target68, maskMove104), (target69, maskMove105)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-254103) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove89), (target24, maskMove120), (target29, maskMove110), (target43, maskMove98), (target48, maskMove99), (target35, maskMove116), (target40, maskMove111), (target53, maskMove100), (target58, maskMove101), (target50, maskMove119), (target59, maskMove112), (target61, maskMove102), (target65, maskMove103), (target63, maskMove117), (target66, maskMove113), (target68, maskMove104), (target69, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (135779) 67108864, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, maskMove121), (target71, maskMove122), (target75, maskMove123), (target80, maskMove124), (target88, maskMove125), (target82, maskMove126), (target90, maskMove127), (target97, maskMove128), (target101, maskMove129), (target93, maskMove130), (target105, maskMove131), (target116, maskMove132), (target123, maskMove133), (target119, maskMove134), (target127, maskMove135), (target146, maskMove136), (target150, maskMove137), (target111, maskMove138), (target113, maskMove139), (target133, maskMove140), (target138, maskMove141), (target136, maskMove142), (target142, maskMove143), (target154, maskMove144), (target158, maskMove145), (target161, maskMove146), (target165, maskMove147), (target170, maskMove148), (target182, maskMove149), (target175, maskMove150), (target184, maskMove151), (target186, maskMove152), (target188, maskMove153)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (45849) 67108864, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove121), (target73, maskMove154), (target75, maskMove123), (target84, maskMove155), (target88, maskMove125), (target86, maskMove156), (target90, maskMove127), (target99, maskMove157), (target101, maskMove129), (target103, maskMove158), (target105, maskMove131), (target121, maskMove159), (target123, maskMove133), (target125, maskMove160), (target127, maskMove135), (target148, maskMove161), (target150, maskMove137), (target109, maskMove162), (target113, maskMove139), (target131, maskMove163), (target138, maskMove141), (target140, maskMove164), (target142, maskMove143), (target156, maskMove165), (target158, maskMove145), (target164, maskMove166), (target165, maskMove147), (target181, maskMove167), (target182, maskMove149), (target183, maskMove168), (target184, maskMove151), (target187, maskMove169), (target188, maskMove153)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-32539) 8388608, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove121), (target77, maskMove170), (target80, maskMove124), (target84, maskMove155), (target88, maskMove125), (target95, maskMove171), (target97, maskMove128), (target99, maskMove157), (target101, maskMove129), (target114, maskMove172), (target116, maskMove132), (target121, maskMove159), (target123, maskMove133), (target144, maskMove173), (target146, maskMove136), (target148, maskMove161), (target150, maskMove137), (target129, maskMove174), (target133, maskMove140), (target131, maskMove163), (target138, maskMove141), (target152, maskMove175), (target154, maskMove144), (target156, maskMove165), (target158, maskMove145), (target168, maskMove176), (target170, maskMove148), (target181, maskMove167), (target182, maskMove149), (target185, maskMove177), (target186, maskMove152), (target187, maskMove169), (target188, maskMove153)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07312
