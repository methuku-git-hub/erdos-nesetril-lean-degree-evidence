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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows04368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150815
  destination := 39549
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150847
  destination := 39551
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675103
  destination := 41982
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675135
  destination := 41983
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199391
  destination := 42494
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199423
  destination := 42495
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723679
  destination := 43006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723711
  destination := 43007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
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
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, ⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, ⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys207.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys671.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys761.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys927.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (2367 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (2367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (2863 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (2863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (2879 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (2879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (6843 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (6847 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (39479 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (39479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (39487 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (39487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (39549 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (41953 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (41953 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (41982 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (41982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (41983 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (41983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (42047 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (42047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (42111 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42239 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (42430 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (42430 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (42431 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (42431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (43006 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (43006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (43007 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (43007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-103177) 33554432, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target27, maskMove1), (target31, maskMove2), (target35, maskMove3), (target37, maskMove4), (target35, maskMove5), (target37, maskMove6), (target47, maskMove7), (target51, maskMove8), (target40, maskMove9), (target44, maskMove10), (target48, maskMove11), (target52, maskMove12), (target48, maskMove13), (target52, maskMove14), (target57, maskMove15), (target59, maskMove16), (target63, maskMove17), (target67, maskMove18), (target71, maskMove19), (target73, maskMove20), (target71, maskMove21), (target73, maskMove22), (target83, maskMove23), (target87, maskMove24), (target76, maskMove25), (target80, maskMove26), (target84, maskMove27), (target88, maskMove28), (target84, maskMove29), (target88, maskMove30), (target91, maskMove31), (target93, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (104183) 67108864, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove33), (target28, maskMove34), (target32, maskMove35), (target35, maskMove3), (target37, maskMove4), (target39, maskMove36), (target43, maskMove37), (target47, maskMove7), (target51, maskMove8), (target35, maskMove38), (target37, maskMove39), (target48, maskMove11), (target52, maskMove12), (target47, maskMove40), (target51, maskMove41), (target57, maskMove15), (target59, maskMove16), (target64, maskMove42), (target68, maskMove43), (target71, maskMove19), (target73, maskMove20), (target75, maskMove44), (target79, maskMove45), (target83, maskMove23), (target87, maskMove24), (target71, maskMove46), (target73, maskMove47), (target84, maskMove27), (target88, maskMove28), (target83, maskMove48), (target87, maskMove49), (target91, maskMove31), (target93, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (104183) 67108864, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-103177) 33554432, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target27, maskMove1), (target31, maskMove2), (target35, maskMove3), (target37, maskMove4), (target35, maskMove5), (target37, maskMove6), (target47, maskMove7), (target51, maskMove8), (target40, maskMove9), (target44, maskMove10), (target48, maskMove11), (target52, maskMove12), (target48, maskMove13), (target52, maskMove14), (target57, maskMove15), (target59, maskMove16), (target63, maskMove17), (target67, maskMove18), (target71, maskMove19), (target73, maskMove20), (target71, maskMove21), (target73, maskMove22), (target83, maskMove23), (target87, maskMove24), (target76, maskMove25), (target80, maskMove26), (target84, maskMove27), (target88, maskMove28), (target84, maskMove29), (target88, maskMove30), (target91, maskMove31), (target93, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-100491) 8388608, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove50), (target55, maskMove51), (target61, maskMove52), (target63, maskMove17), (target67, maskMove18), (target64, maskMove42), (target68, maskMove43), (target71, maskMove19), (target73, maskMove20), (target64, maskMove53), (target68, maskMove54), (target71, maskMove21), (target73, maskMove22), (target75, maskMove44), (target79, maskMove45), (target83, maskMove23), (target87, maskMove24), (target63, maskMove55), (target67, maskMove56), (target76, maskMove25), (target80, maskMove26), (target71, maskMove46), (target73, maskMove47), (target84, maskMove27), (target88, maskMove28), (target71, maskMove57), (target73, maskMove58), (target84, maskMove29), (target88, maskMove30), (target83, maskMove48), (target87, maskMove49), (target91, maskMove31), (target93, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1046439) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove59), (target9, maskMove50), (target12, maskMove60), (target13, maskMove61), (target15, maskMove62), (target13, maskMove63), (target15, maskMove64), (target18, maskMove65), (target22, maskMove66), (target12, maskMove67), (target19, maskMove68), (target15, maskMove69), (target23, maskMove70), (target15, maskMove71), (target23, maskMove72), (target22, maskMove73), (target25, maskMove74)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-529439) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove75), (target10, maskMove76), (target12, maskMove60), (target14, maskMove77), (target15, maskMove62), (target14, maskMove78), (target15, maskMove64), (target20, maskMove79), (target22, maskMove66), (target17, maskMove80), (target19, maskMove68), (target21, maskMove81), (target23, maskMove70), (target21, maskMove82), (target23, maskMove72), (target24, maskMove83), (target25, maskMove74)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-305483) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove84), (target11, maskMove85), (target13, maskMove61), (target14, maskMove77), (target15, maskMove62), (target16, maskMove86), (target18, maskMove65), (target20, maskMove79), (target22, maskMove66), (target14, maskMove87), (target15, maskMove69), (target21, maskMove81), (target23, maskMove70), (target20, maskMove88), (target22, maskMove73), (target24, maskMove83), (target25, maskMove74)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-305483) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-529439) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove75), (target10, maskMove76), (target12, maskMove60), (target14, maskMove77), (target15, maskMove62), (target14, maskMove78), (target15, maskMove64), (target20, maskMove79), (target22, maskMove66), (target17, maskMove80), (target19, maskMove68), (target21, maskMove81), (target23, maskMove70), (target21, maskMove82), (target23, maskMove72), (target24, maskMove83), (target25, maskMove74)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-251025) 16777216, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove50), (target26, maskMove89), (target33, maskMove2), (target34, maskMove35), (target38, maskMove4), (target34, maskMove90), (target38, maskMove6), (target45, maskMove37), (target53, maskMove8), (target33, maskMove91), (target46, maskMove10), (target38, maskMove39), (target54, maskMove12), (target38, maskMove92), (target54, maskMove14), (target53, maskMove41), (target60, maskMove16), (target62, maskMove93), (target69, maskMove18), (target70, maskMove43), (target74, maskMove20), (target70, maskMove54), (target74, maskMove22), (target81, maskMove45), (target89, maskMove24), (target69, maskMove56), (target82, maskMove26), (target74, maskMove47), (target90, maskMove28), (target74, maskMove58), (target90, maskMove30), (target89, maskMove49), (target94, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (251505) 33554432, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove0), (target29, maskMove1), (target33, maskMove2), (target36, maskMove3), (target38, maskMove4), (target36, maskMove5), (target38, maskMove6), (target49, maskMove7), (target53, maskMove8), (target42, maskMove9), (target46, maskMove10), (target50, maskMove11), (target54, maskMove12), (target50, maskMove13), (target54, maskMove14), (target58, maskMove15), (target60, maskMove16), (target65, maskMove17), (target69, maskMove18), (target72, maskMove19), (target74, maskMove20), (target72, maskMove21), (target74, maskMove22), (target85, maskMove23), (target89, maskMove24), (target78, maskMove25), (target82, maskMove26), (target86, maskMove27), (target90, maskMove28), (target86, maskMove29), (target90, maskMove30), (target92, maskMove31), (target94, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-47227) 16777216, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove33), (target30, maskMove34), (target34, maskMove35), (target36, maskMove3), (target38, maskMove4), (target41, maskMove36), (target45, maskMove37), (target49, maskMove7), (target53, maskMove8), (target36, maskMove38), (target38, maskMove39), (target50, maskMove11), (target54, maskMove12), (target49, maskMove40), (target53, maskMove41), (target58, maskMove15), (target60, maskMove16), (target66, maskMove42), (target70, maskMove43), (target72, maskMove19), (target74, maskMove20), (target77, maskMove44), (target81, maskMove45), (target85, maskMove23), (target89, maskMove24), (target72, maskMove46), (target74, maskMove47), (target86, maskMove27), (target90, maskMove28), (target85, maskMove48), (target89, maskMove49), (target92, maskMove31), (target94, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-47227) 16777216, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (251505) 33554432, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove0), (target29, maskMove1), (target33, maskMove2), (target36, maskMove3), (target38, maskMove4), (target36, maskMove5), (target38, maskMove6), (target49, maskMove7), (target53, maskMove8), (target42, maskMove9), (target46, maskMove10), (target50, maskMove11), (target54, maskMove12), (target50, maskMove13), (target54, maskMove14), (target58, maskMove15), (target60, maskMove16), (target65, maskMove17), (target69, maskMove18), (target72, maskMove19), (target74, maskMove20), (target72, maskMove21), (target74, maskMove22), (target85, maskMove23), (target89, maskMove24), (target78, maskMove25), (target82, maskMove26), (target86, maskMove27), (target90, maskMove28), (target86, maskMove29), (target90, maskMove30), (target92, maskMove31), (target94, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1140561) 67108864, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove50), (target56, maskMove51), (target62, maskMove93), (target65, maskMove17), (target69, maskMove18), (target66, maskMove42), (target70, maskMove43), (target72, maskMove19), (target74, maskMove20), (target66, maskMove53), (target70, maskMove54), (target72, maskMove21), (target74, maskMove22), (target77, maskMove44), (target81, maskMove45), (target85, maskMove23), (target89, maskMove24), (target65, maskMove55), (target69, maskMove56), (target78, maskMove25), (target82, maskMove26), (target72, maskMove46), (target74, maskMove47), (target86, maskMove27), (target90, maskMove28), (target72, maskMove57), (target74, maskMove58), (target86, maskMove29), (target90, maskMove30), (target85, maskMove48), (target89, maskMove49), (target92, maskMove31), (target94, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows04368
