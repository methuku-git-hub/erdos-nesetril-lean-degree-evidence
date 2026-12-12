module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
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
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03696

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
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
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
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1050847
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, ⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys191.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, ⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, ⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, ⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys511.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys1023.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys639.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys759.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys767.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1791.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (2303 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (2303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (2551 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (2551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (2559 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (2559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (6647 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (6647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (6655 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (6655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39415 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (39423 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (39423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39487 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39678 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (39935 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (39935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (40511 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (40511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (40958 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (40958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (40959 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (40959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[5]? = some ⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-562511) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove0), (target49, maskMove1), (target52, maskMove2), (target54, maskMove3), (target57, maskMove4), (target54, maskMove5), (target57, maskMove6), (target60, maskMove7), (target62, maskMove8), (target73, maskMove9), (target79, maskMove10), (target83, maskMove11), (target89, maskMove12), (target83, maskMove13), (target89, maskMove14), (target94, maskMove15), (target97, maskMove16), (target73, maskMove17), (target79, maskMove18), (target83, maskMove19), (target89, maskMove20), (target83, maskMove21), (target89, maskMove22), (target94, maskMove23), (target97, maskMove24), (target106, maskMove25), (target110, maskMove26), (target113, maskMove27), (target117, maskMove28), (target113, maskMove29), (target117, maskMove30), (target120, maskMove31), (target122, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-879289) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, maskMove33), (target65, maskMove34), (target68, maskMove35), (target70, maskMove36), (target76, maskMove37), (target70, maskMove38), (target76, maskMove39), (target82, maskMove40), (target88, maskMove41), (target73, maskMove9), (target79, maskMove10), (target83, maskMove11), (target89, maskMove12), (target83, maskMove13), (target89, maskMove14), (target94, maskMove15), (target97, maskMove16), (target100, maskMove42), (target102, maskMove43), (target104, maskMove44), (target108, maskMove45), (target104, maskMove46), (target108, maskMove47), (target112, maskMove48), (target116, maskMove49), (target106, maskMove25), (target110, maskMove26), (target113, maskMove27), (target117, maskMove28), (target113, maskMove29), (target117, maskMove30), (target120, maskMove31), (target122, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-879289) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1038809) 67108864, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove50), (target24, maskMove0), (target27, maskMove51), (target28, maskMove52), (target31, maskMove53), (target28, maskMove54), (target31, maskMove55), (target32, maskMove56), (target35, maskMove57), (target36, maskMove58), (target39, maskMove59), (target40, maskMove60), (target43, maskMove61), (target40, maskMove62), (target43, maskMove63), (target44, maskMove64), (target46, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1123551) 67108864, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove50), (target25, maskMove66), (target27, maskMove51), (target29, maskMove67), (target31, maskMove53), (target29, maskMove68), (target31, maskMove55), (target34, maskMove69), (target35, maskMove57), (target37, maskMove70), (target39, maskMove59), (target41, maskMove71), (target43, maskMove61), (target41, maskMove72), (target43, maskMove63), (target45, maskMove73), (target46, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-747441) 33554432, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove74), (target26, maskMove75), (target28, maskMove52), (target29, maskMove67), (target31, maskMove53), (target30, maskMove76), (target32, maskMove56), (target34, maskMove69), (target35, maskMove57), (target38, maskMove77), (target40, maskMove60), (target41, maskMove71), (target43, maskMove61), (target42, maskMove78), (target44, maskMove64), (target45, maskMove73), (target46, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-747441) 33554432, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1037815) 67108864, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove50), (target33, maskMove79), (target36, maskMove58), (target37, maskMove70), (target39, maskMove59), (target38, maskMove77), (target40, maskMove60), (target41, maskMove71), (target43, maskMove61), (target38, maskMove80), (target40, maskMove62), (target41, maskMove72), (target43, maskMove63), (target42, maskMove78), (target44, maskMove64), (target45, maskMove73), (target46, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-256291) 16777216, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, maskMove0), (target47, maskMove81), (target51, maskMove82), (target53, maskMove83), (target58, maskMove84), (target53, maskMove2), (target58, maskMove4), (target59, maskMove6), (target63, maskMove8), (target67, maskMove35), (target77, maskMove37), (target80, maskMove39), (target90, maskMove41), (target80, maskMove10), (target90, maskMove12), (target92, maskMove14), (target98, maskMove16), (target69, maskMove85), (target78, maskMove86), (target81, maskMove87), (target91, maskMove88), (target81, maskMove18), (target91, maskMove20), (target93, maskMove22), (target99, maskMove24), (target103, maskMove43), (target109, maskMove45), (target111, maskMove47), (target118, maskMove49), (target111, maskMove26), (target118, maskMove28), (target119, maskMove30), (target123, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (132495) 33554432, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, maskMove0), (target48, maskMove89), (target51, maskMove82), (target55, maskMove90), (target58, maskMove84), (target55, maskMove3), (target58, maskMove4), (target61, maskMove7), (target63, maskMove8), (target71, maskMove36), (target77, maskMove37), (target84, maskMove40), (target90, maskMove41), (target84, maskMove11), (target90, maskMove12), (target95, maskMove15), (target98, maskMove16), (target72, maskMove91), (target78, maskMove86), (target85, maskMove92), (target91, maskMove88), (target85, maskMove19), (target91, maskMove20), (target96, maskMove23), (target99, maskMove24), (target105, maskMove44), (target109, maskMove45), (target114, maskMove48), (target118, maskMove49), (target114, maskMove27), (target118, maskMove28), (target121, maskMove31), (target123, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (186133) 67108864, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, maskMove93), (target50, maskMove94), (target53, maskMove83), (target55, maskMove90), (target58, maskMove84), (target56, maskMove5), (target59, maskMove6), (target61, maskMove7), (target63, maskMove8), (target74, maskMove38), (target80, maskMove39), (target84, maskMove40), (target90, maskMove41), (target86, maskMove13), (target92, maskMove14), (target95, maskMove15), (target98, maskMove16), (target75, maskMove95), (target81, maskMove87), (target85, maskMove92), (target91, maskMove88), (target87, maskMove21), (target93, maskMove22), (target96, maskMove23), (target99, maskMove24), (target107, maskMove46), (target111, maskMove47), (target114, maskMove48), (target118, maskMove49), (target115, maskMove29), (target119, maskMove30), (target121, maskMove31), (target123, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (186133) 67108864, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-104911) 67108864, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, maskMove0), (target64, maskMove34), (target67, maskMove35), (target71, maskMove36), (target77, maskMove37), (target74, maskMove38), (target80, maskMove39), (target84, maskMove40), (target90, maskMove41), (target74, maskMove9), (target80, maskMove10), (target84, maskMove11), (target90, maskMove12), (target86, maskMove13), (target92, maskMove14), (target95, maskMove15), (target98, maskMove16), (target101, maskMove42), (target103, maskMove43), (target105, maskMove44), (target109, maskMove45), (target107, maskMove46), (target111, maskMove47), (target114, maskMove48), (target118, maskMove49), (target107, maskMove25), (target111, maskMove26), (target114, maskMove27), (target118, maskMove28), (target115, maskMove29), (target119, maskMove30), (target121, maskMove31), (target123, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (28531) 33554432, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, maskMove0), (target66, maskMove96), (target69, maskMove85), (target72, maskMove91), (target78, maskMove86), (target75, maskMove95), (target81, maskMove87), (target85, maskMove92), (target91, maskMove88), (target75, maskMove17), (target81, maskMove18), (target85, maskMove19), (target91, maskMove20), (target87, maskMove21), (target93, maskMove22), (target96, maskMove23), (target99, maskMove24), (target101, maskMove42), (target103, maskMove43), (target105, maskMove44), (target109, maskMove45), (target107, maskMove46), (target111, maskMove47), (target114, maskMove48), (target118, maskMove49), (target107, maskMove25), (target111, maskMove26), (target114, maskMove27), (target118, maskMove28), (target115, maskMove29), (target119, maskMove30), (target121, maskMove31), (target123, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-2681895) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove97), (target7, maskMove98), (target9, maskMove99), (target11, maskMove100), (target13, maskMove101), (target12, maskMove102), (target15, maskMove103), (target16, maskMove104), (target17, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-767391) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove97), (target2, maskMove50), (target8, maskMove106), (target9, maskMove99), (target13, maskMove101), (target10, maskMove107), (target14, maskMove108), (target15, maskMove103), (target17, maskMove105)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows03696
