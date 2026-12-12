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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove115 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove116 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove117 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove118 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove119 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove120 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove121 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove122 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove131 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove132 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove133 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove134 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove135 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove140 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove141 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys15 : List PatternKey := [⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (5907 : ActiveMask 4) ReplayCompact.Counts6.actions125 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions125 ReplayCompact.Counts6.actionsOK125 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (2552 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (2552 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (2862 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (2862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (3064 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (3064 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (6826 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (6826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (6887 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (6887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (6895 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (6895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (6904 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (6904 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (7151 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (7151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (7152 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (7152 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (39459 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (39459 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (39536 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (39536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (39537 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (39537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (39655 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (39655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (39664 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (39664 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (39672 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (39672 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (39919 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (39919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (39920 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (39920 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (40498 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (40498 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (41954 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (41954 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (41964 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (41964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (42108 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (42108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (42220 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (42220 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (42418 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (42418 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (42422 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (42422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (43884 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (43884 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (43891 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (43891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (43895 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (44337 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (44337 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (44466 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (44466 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (48045 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (48045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (48047 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (48047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (48048 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (48048 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (48111 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (48111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (48112 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (48112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (48628 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (48628 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (48636 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (48636 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (48637 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (48637 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (48639 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (48639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (48689 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (48689 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (48690 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (48690 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (48692 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (48692 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (48700 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (48700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (48701 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (48701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[71]? = some ⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[73]? = some ⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[77]? = some ⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[81]? = some ⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys633[24]? = some ⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys663[85]? = some ⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys694[128]? = some ⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[81]? = some ⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[82]? = some ⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys760[1]? = some ⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys760[2]? = some ⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys760[3]? = some ⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys760[4]? = some ⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys760[5]? = some ⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys760[11]? = some ⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys761[69]? = some ⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[92]? = some ⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[114]? = some ⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[64]? = some ⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[33]? = some ⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[106]? = some ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1788[38]? = some ⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1881[96]? = some ⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[249]? = some ⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[2]? = some ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[1]? = some ⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[1]? = some ⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[1]? = some ⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[1]? = some ⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[1]? = some ⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[1]? = some ⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (22899) 16777216, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove0), (target40, maskMove1), (target41, maskMove2), (target41, maskMove3), (target44, maskMove4), (target54, maskMove5), (target55, maskMove6), (target55, maskMove7), (target59, maskMove8), (target77, maskMove9), (target78, maskMove10), (target82, maskMove11), (target83, maskMove12), (target90, maskMove13), (target91, maskMove14), (target95, maskMove15), (target96, maskMove16), (target77, maskMove17), (target82, maskMove18), (target78, maskMove19), (target83, maskMove20), (target90, maskMove21), (target95, maskMove22), (target91, maskMove23), (target96, maskMove24), (target109, maskMove25), (target110, maskMove26), (target110, maskMove27), (target111, maskMove28), (target112, maskMove29), (target113, maskMove30), (target113, maskMove31), (target114, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (22899) 16777216, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (35455) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove33), (target49, maskMove34), (target53, maskMove35), (target67, maskMove36), (target68, maskMove37), (target77, maskMove9), (target78, maskMove10), (target82, maskMove11), (target83, maskMove12), (target77, maskMove38), (target78, maskMove39), (target82, maskMove40), (target83, maskMove41), (target90, maskMove13), (target91, maskMove14), (target95, maskMove15), (target96, maskMove16), (target104, maskMove42), (target107, maskMove43), (target107, maskMove44), (target108, maskMove45), (target109, maskMove25), (target110, maskMove26), (target110, maskMove27), (target111, maskMove28), (target109, maskMove46), (target110, maskMove47), (target110, maskMove48), (target111, maskMove49), (target112, maskMove29), (target113, maskMove30), (target113, maskMove31), (target114, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (35455) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove33), (target49, maskMove34), (target53, maskMove35), (target67, maskMove36), (target68, maskMove37), (target77, maskMove9), (target78, maskMove10), (target82, maskMove11), (target83, maskMove12), (target77, maskMove38), (target78, maskMove39), (target82, maskMove40), (target83, maskMove41), (target90, maskMove13), (target91, maskMove14), (target95, maskMove15), (target96, maskMove16), (target104, maskMove42), (target107, maskMove43), (target107, maskMove44), (target108, maskMove45), (target109, maskMove25), (target110, maskMove26), (target110, maskMove27), (target111, maskMove28), (target109, maskMove46), (target110, maskMove47), (target110, maskMove48), (target111, maskMove49), (target112, maskMove29), (target113, maskMove30), (target113, maskMove31), (target114, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-2241387) 33554432, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove50), (target13, maskMove51), (target26, maskMove52), (target18, maskMove53), (target27, maskMove54), (target22, maskMove55), (target28, maskMove56), (target23, maskMove57), (target29, maskMove58), (target22, maskMove59), (target28, maskMove60), (target23, maskMove61), (target29, maskMove62), (target30, maskMove63), (target31, maskMove64), (target32, maskMove65), (target33, maskMove66)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-27693) 524288, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove50), (target5, maskMove67), (target15, maskMove68), (target17, maskMove69), (target20, maskMove70), (target17, maskMove71), (target20, maskMove72), (target24, maskMove73), (target25, maskMove74), (target18, maskMove53), (target27, maskMove54), (target23, maskMove57), (target29, maskMove58), (target23, maskMove61), (target29, maskMove62), (target32, maskMove65), (target33, maskMove66)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-315071) 16777216, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove75), (target6, maskMove76), (target16, maskMove77), (target17, maskMove69), (target20, maskMove70), (target19, maskMove78), (target21, maskMove79), (target24, maskMove73), (target25, maskMove74), (target22, maskMove55), (target28, maskMove56), (target23, maskMove57), (target29, maskMove58), (target30, maskMove63), (target31, maskMove64), (target32, maskMove65), (target33, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-315071) 16777216, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-3555061) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove50), (target4, maskMove80), (target15, maskMove68), (target16, maskMove77), (target20, maskMove70), (target16, maskMove81), (target20, maskMove72), (target21, maskMove79), (target25, maskMove74), (target26, maskMove52), (target27, maskMove54), (target28, maskMove56), (target29, maskMove58), (target28, maskMove60), (target29, maskMove62), (target31, maskMove64), (target33, maskMove66)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (417077) 67108864, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove82), (target34, maskMove83), (target37, maskMove84), (target42, maskMove85), (target46, maskMove86), (target42, maskMove87), (target46, maskMove88), (target57, maskMove89), (target61, maskMove90), (target51, maskMove91), (target65, maskMove92), (target75, maskMove93), (target80, maskMove94), (target75, maskMove95), (target80, maskMove96), (target93, maskMove97), (target98, maskMove98), (target72, maskMove99), (target74, maskMove100), (target87, maskMove101), (target89, maskMove102), (target87, maskMove103), (target89, maskMove104), (target101, maskMove105), (target105, maskMove106), (target115, maskMove107), (target118, maskMove108), (target121, maskMove109), (target124, maskMove110), (target121, maskMove111), (target124, maskMove112), (target127, maskMove113), (target130, maskMove114)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-3587339) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove82), (target36, maskMove115), (target37, maskMove84), (target45, maskMove116), (target46, maskMove86), (target45, maskMove117), (target46, maskMove88), (target60, maskMove118), (target61, maskMove90), (target64, maskMove119), (target65, maskMove92), (target79, maskMove120), (target80, maskMove94), (target79, maskMove121), (target80, maskMove96), (target97, maskMove122), (target98, maskMove98), (target69, maskMove123), (target74, maskMove100), (target85, maskMove124), (target89, maskMove102), (target85, maskMove125), (target89, maskMove104), (target103, maskMove126), (target105, maskMove106), (target117, maskMove127), (target118, maskMove108), (target123, maskMove128), (target124, maskMove110), (target123, maskMove129), (target124, maskMove112), (target129, maskMove130), (target130, maskMove114)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (465023) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove131), (target39, maskMove132), (target42, maskMove85), (target45, maskMove116), (target46, maskMove86), (target56, maskMove133), (target57, maskMove89), (target60, maskMove118), (target61, maskMove90), (target70, maskMove134), (target75, maskMove93), (target79, maskMove120), (target80, maskMove94), (target92, maskMove135), (target93, maskMove97), (target97, maskMove122), (target98, maskMove98), (target84, maskMove136), (target87, maskMove101), (target85, maskMove124), (target89, maskMove102), (target100, maskMove137), (target101, maskMove105), (target103, maskMove126), (target105, maskMove106), (target120, maskMove138), (target121, maskMove109), (target123, maskMove128), (target124, maskMove110), (target126, maskMove139), (target127, maskMove113), (target129, maskMove130), (target130, maskMove114)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (465023) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-198121) 67108864, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove82), (target48, maskMove140), (target51, maskMove91), (target64, maskMove119), (target65, maskMove92), (target70, maskMove134), (target75, maskMove93), (target79, maskMove120), (target80, maskMove94), (target70, maskMove141), (target75, maskMove95), (target79, maskMove121), (target80, maskMove96), (target92, maskMove135), (target93, maskMove97), (target97, maskMove122), (target98, maskMove98), (target63, maskMove142), (target115, maskMove107), (target117, maskMove127), (target118, maskMove108), (target120, maskMove138), (target121, maskMove109), (target123, maskMove128), (target124, maskMove110), (target120, maskMove143), (target121, maskMove111), (target123, maskMove129), (target124, maskMove112), (target126, maskMove139), (target127, maskMove113), (target129, maskMove130), (target130, maskMove114)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1375033) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove82), (target50, maskMove144), (target72, maskMove99), (target69, maskMove123), (target74, maskMove100), (target84, maskMove136), (target87, maskMove101), (target85, maskMove124), (target89, maskMove102), (target84, maskMove145), (target87, maskMove103), (target85, maskMove125), (target89, maskMove104), (target100, maskMove137), (target101, maskMove105), (target103, maskMove126), (target105, maskMove106), (target63, maskMove142), (target115, maskMove107), (target117, maskMove127), (target118, maskMove108), (target120, maskMove138), (target121, maskMove109), (target123, maskMove128), (target124, maskMove110), (target120, maskMove143), (target121, maskMove111), (target123, maskMove129), (target124, maskMove112), (target126, maskMove139), (target127, maskMove113), (target129, maskMove130), (target130, maskMove114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (805257) 67108864, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove82), (target35, maskMove83), (target38, maskMove84), (target43, maskMove85), (target47, maskMove86), (target43, maskMove87), (target47, maskMove88), (target58, maskMove89), (target62, maskMove90), (target52, maskMove91), (target66, maskMove92), (target76, maskMove93), (target81, maskMove94), (target76, maskMove95), (target81, maskMove96), (target94, maskMove97), (target99, maskMove98), (target71, maskMove99), (target73, maskMove100), (target86, maskMove101), (target88, maskMove102), (target86, maskMove103), (target88, maskMove104), (target102, maskMove105), (target106, maskMove106), (target116, maskMove107), (target119, maskMove108), (target122, maskMove109), (target125, maskMove110), (target122, maskMove111), (target125, maskMove112), (target128, maskMove113), (target131, maskMove114)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06640
