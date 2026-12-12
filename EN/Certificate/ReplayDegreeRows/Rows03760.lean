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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1050847
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, ⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, ⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, ⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, ⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩, ⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, ⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, ⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys191.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, ⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, ⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, ⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, ⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys511.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys1023.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys639.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys759.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys767.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1791.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (2303 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (2303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (2551 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (2551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (2559 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (2559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (6647 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (6647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (6655 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (6655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39415 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (39423 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (39423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39487 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39678 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (39935 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (39935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (40511 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (40511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (40958 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (40958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (40959 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (40959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1639641) 67108864, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove0), (target25, maskMove1), (target27, maskMove2), (target30, maskMove3), (target33, maskMove4), (target30, maskMove5), (target33, maskMove6), (target37, maskMove7), (target39, maskMove8), (target45, maskMove9), (target48, maskMove10), (target52, maskMove11), (target56, maskMove12), (target52, maskMove13), (target56, maskMove14), (target59, maskMove15), (target61, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1014745) 16777216, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target36, maskMove17), (target41, maskMove18), (target44, maskMove19), (target47, maskMove20), (target44, maskMove21), (target47, maskMove22), (target51, maskMove23), (target55, maskMove24), (target45, maskMove9), (target48, maskMove10), (target52, maskMove11), (target56, maskMove12), (target52, maskMove13), (target56, maskMove14), (target59, maskMove15), (target61, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (477125) 67108864, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, maskMove25), (target63, maskMove26), (target66, maskMove27), (target66, maskMove28), (target70, maskMove29), (target67, maskMove30), (target71, maskMove31), (target71, maskMove32), (target73, maskMove33), (target76, maskMove34), (target82, maskMove35), (target82, maskMove36), (target90, maskMove37), (target83, maskMove38), (target91, maskMove39), (target91, maskMove40), (target96, maskMove41), (target77, maskMove42), (target84, maskMove43), (target84, maskMove44), (target92, maskMove45), (target85, maskMove46), (target93, maskMove47), (target93, maskMove48), (target97, maskMove49), (target99, maskMove50), (target102, maskMove51), (target102, maskMove52), (target106, maskMove53), (target103, maskMove54), (target107, maskMove55), (target107, maskMove56), (target109, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-24019) 33554432, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, maskMove58), (target64, maskMove59), (target66, maskMove27), (target68, maskMove60), (target70, maskMove29), (target69, maskMove61), (target71, maskMove31), (target72, maskMove62), (target73, maskMove33), (target78, maskMove63), (target82, maskMove35), (target86, maskMove64), (target90, maskMove37), (target87, maskMove65), (target91, maskMove39), (target94, maskMove66), (target96, maskMove41), (target80, maskMove67), (target84, maskMove43), (target88, maskMove68), (target92, maskMove45), (target89, maskMove69), (target93, maskMove47), (target95, maskMove70), (target97, maskMove49), (target100, maskMove71), (target102, maskMove51), (target104, maskMove72), (target106, maskMove53), (target105, maskMove73), (target107, maskMove55), (target108, maskMove74), (target109, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-24019) 33554432, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-81383) 16777216, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, maskMove25), (target65, maskMove75), (target67, maskMove30), (target69, maskMove61), (target71, maskMove31), (target69, maskMove76), (target71, maskMove32), (target72, maskMove62), (target73, maskMove33), (target79, maskMove77), (target83, maskMove38), (target87, maskMove65), (target91, maskMove39), (target87, maskMove78), (target91, maskMove40), (target94, maskMove66), (target96, maskMove41), (target81, maskMove79), (target85, maskMove46), (target89, maskMove69), (target93, maskMove47), (target89, maskMove80), (target93, maskMove48), (target95, maskMove70), (target97, maskMove49), (target101, maskMove81), (target103, maskMove54), (target105, maskMove73), (target107, maskMove55), (target105, maskMove82), (target107, maskMove56), (target108, maskMove74), (target109, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-509203) 33554432, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove25), (target74, maskMove83), (target76, maskMove34), (target78, maskMove63), (target82, maskMove35), (target78, maskMove84), (target82, maskMove36), (target86, maskMove64), (target90, maskMove37), (target79, maskMove77), (target83, maskMove38), (target87, maskMove65), (target91, maskMove39), (target87, maskMove78), (target91, maskMove40), (target94, maskMove66), (target96, maskMove41), (target98, maskMove85), (target99, maskMove50), (target100, maskMove71), (target102, maskMove51), (target100, maskMove86), (target102, maskMove52), (target104, maskMove72), (target106, maskMove53), (target101, maskMove81), (target103, maskMove54), (target105, maskMove73), (target107, maskMove55), (target105, maskMove82), (target107, maskMove56), (target108, maskMove74), (target109, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (248487) 67108864, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, maskMove25), (target75, maskMove87), (target77, maskMove42), (target80, maskMove67), (target84, maskMove43), (target80, maskMove88), (target84, maskMove44), (target88, maskMove68), (target92, maskMove45), (target81, maskMove79), (target85, maskMove46), (target89, maskMove69), (target93, maskMove47), (target89, maskMove80), (target93, maskMove48), (target95, maskMove70), (target97, maskMove49), (target98, maskMove85), (target99, maskMove50), (target100, maskMove71), (target102, maskMove51), (target100, maskMove86), (target102, maskMove52), (target104, maskMove72), (target106, maskMove53), (target101, maskMove81), (target103, maskMove54), (target105, maskMove73), (target107, maskMove55), (target105, maskMove82), (target107, maskMove56), (target108, maskMove74), (target109, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-558541) 16777216, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove89), (target9, maskMove90), (target12, maskMove91), (target12, maskMove92), (target15, maskMove93), (target13, maskMove94), (target16, maskMove95), (target16, maskMove96), (target17, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-248601) 16777216, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove98), (target3, maskMove0), (target10, maskMove99), (target11, maskMove100), (target14, maskMove101), (target12, maskMove91), (target15, maskMove93), (target16, maskMove95), (target17, maskMove97)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-248601) 16777216, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-8205225) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove89), (target6, maskMove102), (target11, maskMove100), (target11, maskMove103), (target14, maskMove101), (target13, maskMove94), (target16, maskMove95), (target16, maskMove96), (target17, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-374605) 67108864, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove0), (target23, maskMove25), (target28, maskMove104), (target28, maskMove105), (target34, maskMove106), (target29, maskMove2), (target35, maskMove4), (target35, maskMove6), (target40, maskMove8), (target42, maskMove18), (target49, maskMove20), (target49, maskMove22), (target57, maskMove24), (target50, maskMove10), (target58, maskMove12), (target58, maskMove14), (target62, maskMove107)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-273685) 33554432, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove108), (target24, maskMove109), (target28, maskMove104), (target31, maskMove110), (target34, maskMove106), (target32, maskMove3), (target35, maskMove4), (target38, maskMove7), (target40, maskMove8), (target43, maskMove19), (target49, maskMove20), (target53, maskMove23), (target57, maskMove24), (target54, maskMove11), (target58, maskMove12), (target60, maskMove111), (target62, maskMove107)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-273685) 33554432, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-322555) 67108864, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove0), (target26, maskMove112), (target29, maskMove2), (target32, maskMove3), (target35, maskMove4), (target32, maskMove5), (target35, maskMove6), (target38, maskMove7), (target40, maskMove8), (target46, maskMove113), (target50, maskMove10), (target54, maskMove11), (target58, maskMove12), (target54, maskMove13), (target58, maskMove14), (target60, maskMove111), (target62, maskMove107)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03760
