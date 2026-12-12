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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows05920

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
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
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
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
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
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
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
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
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
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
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
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys957.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (7100 : ActiveMask 4) ReplayCompact.Counts6.actions144 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (2429 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (2429 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (2925 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (2925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (2926 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (2941 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (2941 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (2942 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (6827 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (6829 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (6843 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (6845 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (6845 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (6909 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (7094 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (7095 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7102 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (39541 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (39542 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (39549 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (39673 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (39678 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (42101 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (42233 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (42233 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (43815 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (43815 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (43823 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (43895 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (43900 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (43901 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (44026 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (44281 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (44281 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (44283 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (44348 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (44412 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (44412 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (44474 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (44540 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (44924 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (44925 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (44925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[8]? = some ⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[9]? = some ⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[10]? = some ⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[1]? = some ⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[1]? = some ⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-2045855) 33554432, #[(⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target23, maskMove1), (target27, maskMove2), (target29, maskMove3), (target44, maskMove4), (target31, maskMove5), (target37, maskMove6), (target47, maskMove7), (target51, maskMove8), (target30, maskMove9), (target45, maskMove10), (target38, maskMove11), (target52, maskMove12), (target55, maskMove13), (target57, maskMove14), (target58, maskMove15), (target60, maskMove16)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-119795) 33554432, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove17), (target62, maskMove18), (target68, maskMove19), (target71, maskMove20), (target81, maskMove21), (target75, maskMove22), (target87, maskMove23), (target95, maskMove24), (target103, maskMove25), (target78, maskMove26), (target98, maskMove27), (target90, maskMove28), (target106, maskMove29), (target120, maskMove30), (target124, maskMove31), (target129, maskMove32), (target132, maskMove33), (target108, maskMove34), (target114, maskMove35), (target117, maskMove36), (target136, maskMove37), (target140, maskMove38), (target147, maskMove39), (target155, maskMove40), (target163, maskMove41), (target144, maskMove42), (target160, maskMove43), (target152, maskMove44), (target168, maskMove45), (target171, maskMove46), (target175, maskMove47), (target180, maskMove48), (target183, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1680799) 67108864, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove17), (target64, maskMove50), (target68, maskMove19), (target79, maskMove51), (target81, maskMove21), (target83, maskMove52), (target87, maskMove23), (target99, maskMove53), (target103, maskMove25), (target94, maskMove54), (target98, maskMove27), (target102, maskMove55), (target106, maskMove29), (target122, maskMove56), (target124, maskMove31), (target130, maskMove57), (target132, maskMove33), (target110, maskMove58), (target114, maskMove35), (target134, maskMove59), (target136, maskMove37), (target145, maskMove60), (target147, maskMove39), (target161, maskMove61), (target163, maskMove41), (target158, maskMove62), (target160, maskMove43), (target166, maskMove63), (target168, maskMove45), (target173, maskMove64), (target175, maskMove47), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (3824333) 67108864, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove17), (target67, maskMove66), (target71, maskMove20), (target79, maskMove51), (target81, maskMove21), (target91, maskMove67), (target95, maskMove24), (target99, maskMove53), (target103, maskMove25), (target86, maskMove68), (target90, maskMove28), (target102, maskMove55), (target106, maskMove29), (target127, maskMove69), (target129, maskMove32), (target130, maskMove57), (target132, maskMove33), (target113, maskMove70), (target117, maskMove36), (target134, maskMove59), (target136, maskMove37), (target153, maskMove71), (target155, maskMove40), (target161, maskMove61), (target163, maskMove41), (target150, maskMove72), (target152, maskMove44), (target166, maskMove63), (target168, maskMove45), (target178, maskMove73), (target180, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-2485111) 67108864, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove17), (target72, maskMove74), (target75, maskMove22), (target83, maskMove52), (target87, maskMove23), (target91, maskMove67), (target95, maskMove24), (target99, maskMove53), (target103, maskMove25), (target118, maskMove75), (target120, maskMove30), (target122, maskMove56), (target124, maskMove31), (target127, maskMove69), (target129, maskMove32), (target130, maskMove57), (target132, maskMove33), (target138, maskMove76), (target140, maskMove38), (target145, maskMove60), (target147, maskMove39), (target153, maskMove71), (target155, maskMove40), (target161, maskMove61), (target163, maskMove41), (target169, maskMove77), (target171, maskMove46), (target173, maskMove64), (target175, maskMove47), (target178, maskMove73), (target180, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-410807) 33554432, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove17), (target74, maskMove78), (target78, maskMove26), (target94, maskMove54), (target98, maskMove27), (target86, maskMove68), (target90, maskMove28), (target102, maskMove55), (target106, maskMove29), (target118, maskMove75), (target120, maskMove30), (target122, maskMove56), (target124, maskMove31), (target127, maskMove69), (target129, maskMove32), (target130, maskMove57), (target132, maskMove33), (target142, maskMove79), (target144, maskMove42), (target158, maskMove62), (target160, maskMove43), (target150, maskMove72), (target152, maskMove44), (target166, maskMove63), (target168, maskMove45), (target169, maskMove77), (target171, maskMove46), (target173, maskMove64), (target175, maskMove47), (target178, maskMove73), (target180, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1720629) 33554432, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove17), (target107, maskMove80), (target108, maskMove34), (target110, maskMove58), (target114, maskMove35), (target113, maskMove70), (target117, maskMove36), (target134, maskMove59), (target136, maskMove37), (target138, maskMove76), (target140, maskMove38), (target145, maskMove60), (target147, maskMove39), (target153, maskMove71), (target155, maskMove40), (target161, maskMove61), (target163, maskMove41), (target142, maskMove79), (target144, maskMove42), (target158, maskMove62), (target160, maskMove43), (target150, maskMove72), (target152, maskMove44), (target166, maskMove63), (target168, maskMove45), (target169, maskMove77), (target171, maskMove46), (target173, maskMove64), (target175, maskMove47), (target178, maskMove73), (target180, maskMove48), (target181, maskMove65), (target183, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (370909) 33554432, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove0), (target15, maskMove17), (target19, maskMove81), (target20, maskMove82), (target34, maskMove83), (target24, maskMove84), (target35, maskMove85), (target41, maskMove86), (target49, maskMove87), (target26, maskMove2), (target43, maskMove4), (target36, maskMove6), (target50, maskMove8), (target48, maskMove10), (target53, maskMove12), (target56, maskMove14), (target61, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (1057641) 67108864, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target16, maskMove88), (target19, maskMove81), (target25, maskMove89), (target34, maskMove83), (target21, maskMove90), (target35, maskMove85), (target42, maskMove91), (target49, maskMove87), (target28, maskMove3), (target43, maskMove4), (target46, maskMove92), (target50, maskMove8), (target39, maskMove11), (target53, maskMove12), (target59, maskMove93), (target61, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2073067) 67108864, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target17, maskMove94), (target20, maskMove82), (target25, maskMove89), (target34, maskMove83), (target40, maskMove95), (target41, maskMove86), (target42, maskMove91), (target49, maskMove87), (target32, maskMove5), (target36, maskMove6), (target46, maskMove92), (target50, maskMove8), (target54, maskMove96), (target56, maskMove14), (target59, maskMove93), (target61, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (1764935) 67108864, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target18, maskMove97), (target24, maskMove84), (target21, maskMove90), (target35, maskMove85), (target40, maskMove95), (target41, maskMove86), (target42, maskMove91), (target49, maskMove87), (target33, maskMove9), (target48, maskMove10), (target39, maskMove11), (target53, maskMove12), (target54, maskMove96), (target56, maskMove14), (target59, maskMove93), (target61, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (334205) 33554432, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target22, maskMove1), (target26, maskMove2), (target28, maskMove3), (target43, maskMove4), (target32, maskMove5), (target36, maskMove6), (target46, maskMove92), (target50, maskMove8), (target33, maskMove9), (target48, maskMove10), (target39, maskMove11), (target53, maskMove12), (target54, maskMove96), (target56, maskMove14), (target59, maskMove93), (target61, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1045077) 67108864, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove17), (target63, maskMove18), (target69, maskMove19), (target70, maskMove20), (target82, maskMove21), (target76, maskMove22), (target88, maskMove23), (target96, maskMove24), (target104, maskMove25), (target77, maskMove26), (target97, maskMove27), (target89, maskMove28), (target105, maskMove29), (target121, maskMove30), (target125, maskMove31), (target128, maskMove32), (target133, maskMove33), (target109, maskMove34), (target115, maskMove35), (target116, maskMove98), (target137, maskMove99), (target141, maskMove38), (target148, maskMove39), (target156, maskMove40), (target164, maskMove41), (target143, maskMove42), (target159, maskMove43), (target151, maskMove44), (target167, maskMove45), (target172, maskMove46), (target176, maskMove47), (target179, maskMove48), (target184, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-62239) 67108864, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove17), (target65, maskMove50), (target69, maskMove19), (target80, maskMove51), (target82, maskMove21), (target84, maskMove52), (target88, maskMove23), (target100, maskMove53), (target104, maskMove25), (target93, maskMove54), (target97, maskMove27), (target101, maskMove55), (target105, maskMove29), (target123, maskMove56), (target125, maskMove31), (target131, maskMove57), (target133, maskMove33), (target111, maskMove100), (target115, maskMove35), (target135, maskMove101), (target137, maskMove99), (target146, maskMove60), (target148, maskMove39), (target162, maskMove61), (target164, maskMove41), (target157, maskMove62), (target159, maskMove43), (target165, maskMove63), (target167, maskMove45), (target174, maskMove64), (target176, maskMove47), (target182, maskMove65), (target184, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-256195) 16777216, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove17), (target66, maskMove66), (target70, maskMove20), (target80, maskMove51), (target82, maskMove21), (target92, maskMove67), (target96, maskMove24), (target100, maskMove53), (target104, maskMove25), (target85, maskMove68), (target89, maskMove28), (target101, maskMove55), (target105, maskMove29), (target126, maskMove69), (target128, maskMove32), (target131, maskMove57), (target133, maskMove33), (target112, maskMove70), (target116, maskMove98), (target135, maskMove101), (target137, maskMove99), (target154, maskMove71), (target156, maskMove40), (target162, maskMove61), (target164, maskMove41), (target149, maskMove102), (target151, maskMove44), (target165, maskMove63), (target167, maskMove45), (target177, maskMove73), (target179, maskMove48), (target182, maskMove65), (target184, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-42485) 16777216, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove17), (target73, maskMove74), (target76, maskMove22), (target84, maskMove52), (target88, maskMove23), (target92, maskMove67), (target96, maskMove24), (target100, maskMove53), (target104, maskMove25), (target119, maskMove75), (target121, maskMove30), (target123, maskMove56), (target125, maskMove31), (target126, maskMove69), (target128, maskMove32), (target131, maskMove57), (target133, maskMove33), (target139, maskMove76), (target141, maskMove38), (target146, maskMove60), (target148, maskMove39), (target154, maskMove71), (target156, maskMove40), (target162, maskMove61), (target164, maskMove41), (target170, maskMove77), (target172, maskMove46), (target174, maskMove64), (target176, maskMove47), (target177, maskMove73), (target179, maskMove48), (target182, maskMove65), (target184, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05920
