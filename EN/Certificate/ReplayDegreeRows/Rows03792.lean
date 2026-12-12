module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨2, 1, 0, 0, #[1, 3]⟩, ⟨2, 1, 0, 0, #[2, 2]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (1 : ActiveMask 0) ReplayCompact.Counts2.actions1 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) ReplayCompact.Counts2.actions1 ReplayCompact.Counts2.actionsOK1 _ keysOK0⟩

def keys1 : List PatternKey := [⟨3, 3, 0, 0, #[0, 3, 0]⟩, ⟨3, 3, 0, 0, #[1, 1, 2]⟩, ⟨3, 3, 0, 0, #[1, 2, 0]⟩, ⟨3, 3, 0, 0, #[1, 2, 1]⟩, ⟨3, 3, 0, 0, #[2, 1, 0]⟩, ⟨3, 3, 0, 0, #[2, 1, 1]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (3 : ActiveMask 1) ReplayCompact.Counts3.actions2 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions2 ReplayCompact.Counts3.actionsOK2 _ keysOK1⟩

def keys2 : List PatternKey := [⟨3, 7, 0, 0, #[1, 2, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (7 : ActiveMask 1) ReplayCompact.Counts3.actions3 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions3 ReplayCompact.Counts3.actionsOK3 _ keysOK2⟩

def keys3 : List PatternKey := [⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys7.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, ⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, ⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, ⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, ⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, ⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, ⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, ⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, ⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, ⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys29.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys58.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys220.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys639.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (2303 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (2303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (2551 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (2551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (2559 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (2559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (6647 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (6647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6655 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (39415 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (39415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (39423 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (39423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (39487 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (39487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39678 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39935 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (40511 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (40511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (40958 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (40958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (40959 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (40959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[1, 3]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨2, 1, 0, 0, #[1, 3]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[2, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨2, 1, 0, 0, #[2, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 3, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨3, 3, 0, 0, #[0, 3, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 1, 2]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨3, 3, 0, 0, #[1, 1, 2]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 2, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨3, 3, 0, 0, #[1, 2, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 2, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨3, 3, 0, 0, #[1, 2, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[2, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨3, 3, 0, 0, #[2, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[2, 1, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨3, 3, 0, 0, #[2, 1, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[1, 2, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨3, 7, 0, 0, #[1, 2, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1707271) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target41, maskMove0), (target42, maskMove1), (target45, maskMove2), (target46, maskMove3), (target49, maskMove4), (target46, maskMove5), (target49, maskMove6), (target50, maskMove7), (target52, maskMove8), (target54, maskMove9), (target57, maskMove10), (target58, maskMove11), (target61, maskMove12), (target58, maskMove13), (target61, maskMove14), (target62, maskMove15), (target64, maskMove16), (target54, maskMove17), (target57, maskMove18), (target58, maskMove19), (target61, maskMove20), (target58, maskMove21), (target61, maskMove22), (target62, maskMove23), (target64, maskMove24), (target66, maskMove25), (target69, maskMove26), (target70, maskMove27), (target73, maskMove28), (target70, maskMove29), (target73, maskMove30), (target74, maskMove31), (target76, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (14599) 4194304, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target40, maskMove0), (target43, maskMove33), (target45, maskMove2), (target47, maskMove34), (target49, maskMove4), (target47, maskMove35), (target49, maskMove6), (target51, maskMove36), (target52, maskMove8), (target55, maskMove37), (target57, maskMove10), (target59, maskMove38), (target61, maskMove12), (target59, maskMove39), (target61, maskMove14), (target63, maskMove40), (target64, maskMove16), (target55, maskMove41), (target57, maskMove18), (target59, maskMove42), (target61, maskMove20), (target59, maskMove43), (target61, maskMove22), (target63, maskMove44), (target64, maskMove24), (target67, maskMove45), (target69, maskMove26), (target71, maskMove46), (target73, maskMove28), (target71, maskMove47), (target73, maskMove30), (target75, maskMove48), (target76, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-39923) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target39, maskMove49), (target44, maskMove50), (target46, maskMove3), (target47, maskMove34), (target49, maskMove4), (target48, maskMove51), (target50, maskMove7), (target51, maskMove36), (target52, maskMove8), (target56, maskMove52), (target58, maskMove11), (target59, maskMove38), (target61, maskMove12), (target60, maskMove53), (target62, maskMove15), (target63, maskMove40), (target64, maskMove16), (target56, maskMove54), (target58, maskMove19), (target59, maskMove42), (target61, maskMove20), (target60, maskMove55), (target62, maskMove23), (target63, maskMove44), (target64, maskMove24), (target68, maskMove56), (target70, maskMove27), (target71, maskMove46), (target73, maskMove28), (target72, maskMove57), (target74, maskMove31), (target75, maskMove48), (target76, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-39923) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-459045) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target38, maskMove58), (target53, maskMove59), (target54, maskMove9), (target55, maskMove37), (target57, maskMove10), (target56, maskMove52), (target58, maskMove11), (target59, maskMove38), (target61, maskMove12), (target56, maskMove60), (target58, maskMove13), (target59, maskMove39), (target61, maskMove14), (target60, maskMove53), (target62, maskMove15), (target63, maskMove40), (target64, maskMove16), (target65, maskMove61), (target66, maskMove25), (target67, maskMove45), (target69, maskMove26), (target68, maskMove56), (target70, maskMove27), (target71, maskMove46), (target73, maskMove28), (target68, maskMove62), (target70, maskMove29), (target71, maskMove47), (target73, maskMove30), (target72, maskMove57), (target74, maskMove31), (target75, maskMove48), (target76, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-459045) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2727333) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove63), (target6, maskMove64), (target8, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3272373) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove63), (target4, maskMove66), (target8, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-6768003) 67108864, #[(⟨3, 3, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 1]⟩, -1), (⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove66), (target9, maskMove67), (target17, maskMove68), (target18, maskMove69), (target22, maskMove70)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2320363) 33554432, #[(⟨3, 3, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove66), (target11, maskMove71), (target17, maskMove68), (target20, maskMove72), (target22, maskMove70)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-936133) 16777216, #[(⟨3, 3, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove66), (target14, maskMove73), (target18, maskMove69), (target20, maskMove72), (target22, maskMove70)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (5703047) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove74), (target23, maskMove75), (target27, maskMove76), (target28, maskMove77), (target32, maskMove78), (target31, maskMove79), (target33, maskMove80), (target35, maskMove81), (target37, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3383303) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove74), (target25, maskMove83), (target31, maskMove79), (target29, maskMove84), (target33, maskMove80), (target34, maskMove85), (target35, maskMove81), (target36, maskMove86), (target37, maskMove82)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3286239) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove74), (target24, maskMove87), (target27, maskMove76), (target30, maskMove88), (target32, maskMove78), (target29, maskMove84), (target33, maskMove80), (target36, maskMove86), (target37, maskMove82)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-806859) 4194304, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove74), (target26, maskMove89), (target28, maskMove77), (target30, maskMove88), (target32, maskMove78), (target34, maskMove85), (target35, maskMove81), (target36, maskMove86), (target37, maskMove82)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3810611) 67108864, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 3, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove66), (target10, maskMove71), (target16, maskMove68), (target19, maskMove72), (target21, maskMove70)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03792
