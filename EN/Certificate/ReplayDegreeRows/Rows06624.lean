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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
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
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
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
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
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
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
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
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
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
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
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
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys10 : List PatternKey := [⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2551, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (2551 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (2551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (3055 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (3055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6887 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (6895 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (6895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7151 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (39655 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (39655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39919 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (43891 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (43891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (43895 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48045 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48047 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48111 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48628 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48628 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48636 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48636 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48637 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48637 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48639 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[5]? = some ⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[9]? = some ⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[6]? = some ⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[116]? = some ⟨5, 191, 4, 4, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[117]? = some ⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[120]? = some ⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[125]? = some ⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[6]? = some ⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[73]? = some ⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[245]? = some ⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[5]? = some ⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[71]? = some ⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys1023[3]? = some ⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys639[44]? = some ⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[24]? = some ⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[75]? = some ⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[76]? = some ⟨6, 759, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[77]? = some ⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[78]? = some ⟨6, 759, 4, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[83]? = some ⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[158]? = some ⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[198]? = some ⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[123]? = some ⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[144]? = some ⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[100]? = some ⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[114]? = some ⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 2551, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (36885) 67108864, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, maskMove0), (target40, maskMove1), (target42, maskMove2), (target46, maskMove3), (target48, maskMove4), (target46, maskMove5), (target48, maskMove6), (target57, maskMove7), (target59, maskMove8), (target61, maskMove9), (target64, maskMove10), (target72, maskMove11), (target75, maskMove12), (target72, maskMove13), (target75, maskMove14), (target83, maskMove15), (target86, maskMove16), (target53, maskMove17), (target65, maskMove18), (target70, maskMove19), (target76, maskMove20), (target70, maskMove21), (target76, maskMove22), (target81, maskMove23), (target87, maskMove24), (target91, maskMove25), (target93, maskMove26), (target97, maskMove27), (target99, maskMove28), (target97, maskMove29), (target99, maskMove30), (target103, maskMove31), (target105, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (6603) 33554432, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, maskMove33), (target44, maskMove34), (target45, maskMove35), (target46, maskMove3), (target48, maskMove4), (target55, maskMove36), (target56, maskMove37), (target57, maskMove7), (target59, maskMove8), (target67, maskMove38), (target69, maskMove39), (target72, maskMove11), (target75, maskMove12), (target78, maskMove40), (target80, maskMove41), (target83, maskMove15), (target86, maskMove16), (target68, maskMove42), (target73, maskMove43), (target70, maskMove19), (target76, maskMove20), (target79, maskMove44), (target84, maskMove45), (target81, maskMove23), (target87, maskMove24), (target95, maskMove46), (target96, maskMove47), (target97, maskMove27), (target99, maskMove28), (target101, maskMove48), (target102, maskMove49), (target103, maskMove31), (target105, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (6603) 33554432, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-547315) 16777216, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove0), (target50, maskMove50), (target52, maskMove51), (target61, maskMove9), (target64, maskMove10), (target67, maskMove38), (target69, maskMove39), (target72, maskMove11), (target75, maskMove12), (target67, maskMove52), (target69, maskMove53), (target72, maskMove13), (target75, maskMove14), (target78, maskMove40), (target80, maskMove41), (target83, maskMove15), (target86, maskMove16), (target89, maskMove54), (target90, maskMove55), (target91, maskMove25), (target93, maskMove26), (target95, maskMove46), (target96, maskMove47), (target97, maskMove27), (target99, maskMove28), (target95, maskMove56), (target96, maskMove57), (target97, maskMove29), (target99, maskMove30), (target101, maskMove48), (target102, maskMove49), (target103, maskMove31), (target105, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1119467) 67108864, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove0), (target51, maskMove58), (target62, maskMove59), (target53, maskMove17), (target65, maskMove18), (target68, maskMove42), (target73, maskMove43), (target70, maskMove19), (target76, maskMove20), (target68, maskMove60), (target73, maskMove61), (target70, maskMove21), (target76, maskMove22), (target79, maskMove44), (target84, maskMove45), (target81, maskMove23), (target87, maskMove24), (target89, maskMove54), (target90, maskMove55), (target91, maskMove25), (target93, maskMove26), (target95, maskMove46), (target96, maskMove47), (target97, maskMove27), (target99, maskMove28), (target95, maskMove56), (target96, maskMove57), (target97, maskMove29), (target99, maskMove30), (target101, maskMove48), (target102, maskMove49), (target103, maskMove31), (target105, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2869993) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove62), (target6, maskMove63), (target8, maskMove64), (target8, maskMove65), (target10, maskMove66), (target9, maskMove67), (target11, maskMove68), (target11, maskMove69), (target12, maskMove70)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-2869993) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-503215) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove71), (target2, maskMove72), (target7, maskMove73), (target8, maskMove64), (target10, maskMove66), (target8, maskMove74), (target10, maskMove75), (target11, maskMove68), (target12, maskMove70)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-503215) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-73775) 16777216, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove72), (target19, maskMove76), (target21, maskMove77), (target23, maskMove78), (target25, maskMove79), (target23, maskMove80), (target25, maskMove81), (target27, maskMove82), (target28, maskMove83), (target31, maskMove84), (target33, maskMove85), (target35, maskMove86), (target37, maskMove87), (target35, maskMove88), (target37, maskMove89), (target38, maskMove90), (target39, maskMove91)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-685881) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove72), (target13, maskMove92), (target20, maskMove93), (target20, maskMove94), (target24, maskMove95), (target21, maskMove77), (target25, maskMove79), (target25, maskMove81), (target28, maskMove83), (target29, maskMove96), (target32, maskMove97), (target32, maskMove98), (target36, maskMove99), (target33, maskMove85), (target37, maskMove87), (target37, maskMove89), (target39, maskMove91)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-229549) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove100), (target14, maskMove101), (target20, maskMove93), (target22, maskMove102), (target24, maskMove95), (target23, maskMove78), (target25, maskMove79), (target27, maskMove82), (target28, maskMove83), (target30, maskMove103), (target32, maskMove97), (target34, maskMove104), (target36, maskMove99), (target35, maskMove86), (target37, maskMove87), (target38, maskMove90), (target39, maskMove91)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-229549) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-934501) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove72), (target26, maskMove105), (target29, maskMove96), (target30, maskMove103), (target32, maskMove97), (target30, maskMove106), (target32, maskMove98), (target34, maskMove104), (target36, maskMove99), (target31, maskMove84), (target33, maskMove85), (target35, maskMove86), (target37, maskMove87), (target35, maskMove88), (target37, maskMove89), (target38, maskMove90), (target39, maskMove91)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-166159) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove107), (target41, maskMove108), (target43, maskMove2), (target47, maskMove35), (target49, maskMove4), (target47, maskMove109), (target49, maskMove6), (target58, maskMove37), (target60, maskMove8), (target54, maskMove51), (target66, maskMove10), (target71, maskMove39), (target77, maskMove12), (target71, maskMove53), (target77, maskMove14), (target82, maskMove41), (target88, maskMove16), (target63, maskMove59), (target66, maskMove18), (target74, maskMove43), (target77, maskMove20), (target74, maskMove61), (target77, maskMove22), (target85, maskMove45), (target88, maskMove24), (target92, maskMove55), (target94, maskMove26), (target98, maskMove47), (target100, maskMove28), (target98, maskMove57), (target100, maskMove30), (target104, maskMove49), (target106, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-166159) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove107), (target41, maskMove108), (target43, maskMove2), (target47, maskMove35), (target49, maskMove4), (target47, maskMove109), (target49, maskMove6), (target58, maskMove37), (target60, maskMove8), (target54, maskMove51), (target66, maskMove10), (target71, maskMove39), (target77, maskMove12), (target71, maskMove53), (target77, maskMove14), (target82, maskMove41), (target88, maskMove16), (target63, maskMove59), (target66, maskMove18), (target74, maskMove43), (target77, maskMove20), (target74, maskMove61), (target77, maskMove22), (target85, maskMove45), (target88, maskMove24), (target92, maskMove55), (target94, maskMove26), (target98, maskMove47), (target100, maskMove28), (target98, maskMove57), (target100, maskMove30), (target104, maskMove49), (target106, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06624
