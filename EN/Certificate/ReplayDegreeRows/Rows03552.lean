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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨4, 31, 1, 4, #[0, 0, 0, 3]⟩, ⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩, ⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys63.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys127.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, ⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, ⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, ⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys254.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, ⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys495.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys511.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys635.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys695.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys758.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys763.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys766.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys955.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1789.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 2299, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (2299 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (2299 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (2547 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (2547 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (2550 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (2550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (2555 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (2555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (2558 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (2558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (6643 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (6643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (6645 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (6645 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (6647 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (6647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (6653 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (6653 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (39411 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (39411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (39415 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (39415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (39463 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (39463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (39479 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (39479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (39542 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (39543 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (39548 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (39548 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (39549 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (39671 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (39671 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (39926 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (39926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (39927 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (39927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (40503 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (40503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (40567 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (40567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (40572 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (40572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (40573 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (40573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (40695 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (40695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (40698 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (40698 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (40699 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (40699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 0, 0, 3]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨4, 31, 1, 4, #[0, 0, 0, 3]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 2299, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 2299, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[3]? = some ⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[3]? = some ⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[3]? = some ⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[3]? = some ⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-2044001) 67108864, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, maskMove0), (target62, maskMove1), (target66, maskMove2), (target69, maskMove3), (target74, maskMove4), (target72, maskMove5), (target77, maskMove6), (target78, maskMove7), (target80, maskMove8), (target93, maskMove9), (target95, maskMove10), (target101, maskMove11), (target105, maskMove12), (target104, maskMove13), (target108, maskMove14), (target109, maskMove15), (target111, maskMove16), (target93, maskMove17), (target95, maskMove18), (target101, maskMove19), (target105, maskMove20), (target104, maskMove21), (target108, maskMove22), (target109, maskMove23), (target111, maskMove24), (target124, maskMove25), (target126, maskMove26), (target132, maskMove27), (target136, maskMove28), (target135, maskMove29), (target139, maskMove30), (target140, maskMove31), (target142, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (111081) 16777216, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, maskMove33), (target82, maskMove34), (target83, maskMove35), (target85, maskMove36), (target89, maskMove37), (target88, maskMove38), (target92, maskMove39), (target97, maskMove40), (target99, maskMove41), (target93, maskMove9), (target95, maskMove10), (target101, maskMove11), (target105, maskMove12), (target104, maskMove13), (target108, maskMove14), (target109, maskMove15), (target111, maskMove16), (target113, maskMove42), (target114, maskMove43), (target116, maskMove44), (target120, maskMove45), (target119, maskMove46), (target123, maskMove47), (target128, maskMove48), (target130, maskMove49), (target124, maskMove25), (target126, maskMove26), (target132, maskMove27), (target136, maskMove28), (target135, maskMove29), (target139, maskMove30), (target140, maskMove31), (target142, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (111081) 16777216, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (498071) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove50), (target12, maskMove51), (target16, maskMove52), (target14, maskMove53), (target19, maskMove54), (target17, maskMove55), (target20, maskMove56), (target21, maskMove57), (target22, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (447951) 16777216, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove50), (target5, maskMove59), (target6, maskMove60), (target15, maskMove61), (target18, maskMove62), (target14, maskMove53), (target19, maskMove54), (target21, maskMove57), (target22, maskMove58)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (2347303) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove63), (target4, maskMove64), (target6, maskMove60), (target13, maskMove65), (target18, maskMove62), (target16, maskMove52), (target19, maskMove54), (target20, maskMove56), (target22, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1071279) 33554432, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove50), (target7, maskMove66), (target13, maskMove65), (target15, maskMove61), (target18, maskMove62), (target17, maskMove55), (target20, maskMove56), (target21, maskMove57), (target22, maskMove58)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (853431) 67108864, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove67), (target28, maskMove0), (target32, maskMove68), (target33, maskMove69), (target39, maskMove70), (target34, maskMove71), (target40, maskMove72), (target41, maskMove73), (target46, maskMove74), (target47, maskMove75), (target48, maskMove76), (target49, maskMove77), (target52, maskMove78), (target51, maskMove79), (target55, maskMove80), (target56, maskMove81), (target58, maskMove82)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2658535) 33554432, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove67), (target29, maskMove83), (target32, maskMove68), (target35, maskMove84), (target39, maskMove70), (target37, maskMove85), (target40, maskMove72), (target45, maskMove86), (target46, maskMove74), (target42, maskMove87), (target48, maskMove76), (target44, maskMove88), (target52, maskMove78), (target53, maskMove89), (target55, maskMove80), (target57, maskMove90), (target58, maskMove82)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-95793) 33554432, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove67), (target30, maskMove91), (target33, maskMove69), (target35, maskMove84), (target39, maskMove70), (target38, maskMove92), (target41, maskMove73), (target45, maskMove86), (target46, maskMove74), (target43, maskMove93), (target49, maskMove77), (target44, maskMove88), (target52, maskMove78), (target54, maskMove94), (target56, maskMove81), (target57, maskMove90), (target58, maskMove82)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1253479) 16777216, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove67), (target31, maskMove95), (target34, maskMove71), (target37, maskMove85), (target40, maskMove72), (target38, maskMove92), (target41, maskMove73), (target45, maskMove86), (target46, maskMove74), (target50, maskMove96), (target51, maskMove79), (target53, maskMove89), (target55, maskMove80), (target54, maskMove94), (target56, maskMove81), (target57, maskMove90), (target58, maskMove82)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-4924977) 67108864, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove67), (target36, maskMove97), (target47, maskMove75), (target42, maskMove87), (target48, maskMove76), (target43, maskMove93), (target49, maskMove77), (target44, maskMove88), (target52, maskMove78), (target50, maskMove96), (target51, maskMove79), (target53, maskMove89), (target55, maskMove80), (target54, maskMove94), (target56, maskMove81), (target57, maskMove90), (target58, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1165771) 33554432, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target28, maskMove0), (target59, maskMove98), (target64, maskMove99), (target65, maskMove100), (target73, maskMove101), (target67, maskMove2), (target75, maskMove4), (target76, maskMove6), (target81, maskMove8), (target84, maskMove35), (target90, maskMove37), (target91, maskMove39), (target100, maskMove41), (target96, maskMove10), (target106, maskMove12), (target107, maskMove14), (target112, maskMove16), (target84, maskMove102), (target90, maskMove103), (target91, maskMove104), (target100, maskMove105), (target96, maskMove18), (target106, maskMove20), (target107, maskMove22), (target112, maskMove24), (target115, maskMove43), (target121, maskMove45), (target122, maskMove47), (target131, maskMove49), (target127, maskMove26), (target137, maskMove28), (target138, maskMove30), (target143, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (673177) 16777216, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target27, maskMove0), (target60, maskMove106), (target64, maskMove99), (target68, maskMove107), (target73, maskMove101), (target70, maskMove3), (target75, maskMove4), (target79, maskMove7), (target81, maskMove8), (target86, maskMove36), (target90, maskMove37), (target98, maskMove40), (target100, maskMove41), (target102, maskMove11), (target106, maskMove12), (target110, maskMove15), (target112, maskMove16), (target86, maskMove108), (target90, maskMove103), (target98, maskMove109), (target100, maskMove105), (target102, maskMove19), (target106, maskMove20), (target110, maskMove23), (target112, maskMove24), (target117, maskMove44), (target121, maskMove45), (target129, maskMove48), (target131, maskMove49), (target133, maskMove27), (target137, maskMove28), (target141, maskMove31), (target143, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (131517) 33554432, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target26, maskMove0), (target61, maskMove110), (target65, maskMove100), (target68, maskMove107), (target73, maskMove101), (target71, maskMove5), (target76, maskMove6), (target79, maskMove7), (target81, maskMove8), (target87, maskMove38), (target91, maskMove39), (target98, maskMove40), (target100, maskMove41), (target103, maskMove13), (target107, maskMove14), (target110, maskMove15), (target112, maskMove16), (target87, maskMove111), (target91, maskMove104), (target98, maskMove109), (target100, maskMove105), (target103, maskMove21), (target107, maskMove22), (target110, maskMove23), (target112, maskMove24), (target118, maskMove46), (target122, maskMove47), (target129, maskMove48), (target131, maskMove49), (target134, maskMove29), (target138, maskMove30), (target141, maskMove31), (target143, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1259621) 33554432, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, maskMove0), (target63, maskMove1), (target67, maskMove2), (target70, maskMove3), (target75, maskMove4), (target71, maskMove5), (target76, maskMove6), (target79, maskMove7), (target81, maskMove8), (target94, maskMove9), (target96, maskMove10), (target102, maskMove11), (target106, maskMove12), (target103, maskMove13), (target107, maskMove14), (target110, maskMove15), (target112, maskMove16), (target94, maskMove17), (target96, maskMove18), (target102, maskMove19), (target106, maskMove20), (target103, maskMove21), (target107, maskMove22), (target110, maskMove23), (target112, maskMove24), (target125, maskMove25), (target127, maskMove26), (target133, maskMove27), (target137, maskMove28), (target134, maskMove29), (target138, maskMove30), (target141, maskMove31), (target143, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03552
