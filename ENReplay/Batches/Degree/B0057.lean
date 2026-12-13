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
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import ENReplay.Keys.P008
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2408941) 67108864, #[(⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04636, maskMove0), (EN.Certificate.SharedKeys.v16164, maskMove1), (EN.Certificate.SharedKeys.v16610, maskMove2), (EN.Certificate.SharedKeys.v16615, maskMove3), (EN.Certificate.SharedKeys.v17849, maskMove4), (EN.Certificate.SharedKeys.v16634, maskMove5), (EN.Certificate.SharedKeys.v17886, maskMove6), (EN.Certificate.SharedKeys.v17893, maskMove7), (EN.Certificate.SharedKeys.v21608, maskMove8), (EN.Certificate.SharedKeys.v21731, maskMove9), (EN.Certificate.SharedKeys.v22323, maskMove10), (EN.Certificate.SharedKeys.v22325, maskMove11), (EN.Certificate.SharedKeys.v22883, maskMove12), (EN.Certificate.SharedKeys.v22392, maskMove13), (EN.Certificate.SharedKeys.v23070, maskMove14), (EN.Certificate.SharedKeys.v23075, maskMove15), (EN.Certificate.SharedKeys.v23419, maskMove16), (EN.Certificate.SharedKeys.v21731, maskMove17), (EN.Certificate.SharedKeys.v22323, maskMove18), (EN.Certificate.SharedKeys.v22325, maskMove19), (EN.Certificate.SharedKeys.v22883, maskMove20), (EN.Certificate.SharedKeys.v22392, maskMove21), (EN.Certificate.SharedKeys.v23070, maskMove22), (EN.Certificate.SharedKeys.v23075, maskMove23), (EN.Certificate.SharedKeys.v23419, maskMove24), (EN.Certificate.SharedKeys.v23572, maskMove25), (EN.Certificate.SharedKeys.v23773, maskMove26), (EN.Certificate.SharedKeys.v23775, maskMove27), (EN.Certificate.SharedKeys.v23954, maskMove28), (EN.Certificate.SharedKeys.v23833, maskMove29), (EN.Certificate.SharedKeys.v24012, maskMove30), (EN.Certificate.SharedKeys.v24015, maskMove31), (EN.Certificate.SharedKeys.v24096, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1505567) 33554432, #[(⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04635, maskMove0), (EN.Certificate.SharedKeys.v16460, maskMove33), (EN.Certificate.SharedKeys.v16610, maskMove2), (EN.Certificate.SharedKeys.v17763, maskMove34), (EN.Certificate.SharedKeys.v17849, maskMove4), (EN.Certificate.SharedKeys.v17808, maskMove35), (EN.Certificate.SharedKeys.v17886, maskMove6), (EN.Certificate.SharedKeys.v21587, maskMove36), (EN.Certificate.SharedKeys.v21608, maskMove8), (EN.Certificate.SharedKeys.v22268, maskMove37), (EN.Certificate.SharedKeys.v22323, maskMove10), (EN.Certificate.SharedKeys.v22841, maskMove38), (EN.Certificate.SharedKeys.v22883, maskMove12), (EN.Certificate.SharedKeys.v23004, maskMove39), (EN.Certificate.SharedKeys.v23070, maskMove14), (EN.Certificate.SharedKeys.v23368, maskMove40), (EN.Certificate.SharedKeys.v23419, maskMove16), (EN.Certificate.SharedKeys.v22268, maskMove41), (EN.Certificate.SharedKeys.v22323, maskMove18), (EN.Certificate.SharedKeys.v22841, maskMove42), (EN.Certificate.SharedKeys.v22883, maskMove20), (EN.Certificate.SharedKeys.v23004, maskMove43), (EN.Certificate.SharedKeys.v23070, maskMove22), (EN.Certificate.SharedKeys.v23368, maskMove44), (EN.Certificate.SharedKeys.v23419, maskMove24), (EN.Certificate.SharedKeys.v23725, maskMove45), (EN.Certificate.SharedKeys.v23773, maskMove26), (EN.Certificate.SharedKeys.v23930, maskMove46), (EN.Certificate.SharedKeys.v23954, maskMove28), (EN.Certificate.SharedKeys.v23979, maskMove47), (EN.Certificate.SharedKeys.v24012, maskMove30), (EN.Certificate.SharedKeys.v24051, maskMove48), (EN.Certificate.SharedKeys.v24096, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-464103) 67108864, #[(⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04634, maskMove0), (EN.Certificate.SharedKeys.v16465, maskMove49), (EN.Certificate.SharedKeys.v16615, maskMove3), (EN.Certificate.SharedKeys.v17763, maskMove34), (EN.Certificate.SharedKeys.v17849, maskMove4), (EN.Certificate.SharedKeys.v17820, maskMove50), (EN.Certificate.SharedKeys.v17893, maskMove7), (EN.Certificate.SharedKeys.v21587, maskMove36), (EN.Certificate.SharedKeys.v21608, maskMove8), (EN.Certificate.SharedKeys.v22270, maskMove51), (EN.Certificate.SharedKeys.v22325, maskMove11), (EN.Certificate.SharedKeys.v22841, maskMove38), (EN.Certificate.SharedKeys.v22883, maskMove12), (EN.Certificate.SharedKeys.v23009, maskMove52), (EN.Certificate.SharedKeys.v23075, maskMove15), (EN.Certificate.SharedKeys.v23368, maskMove40), (EN.Certificate.SharedKeys.v23419, maskMove16), (EN.Certificate.SharedKeys.v22270, maskMove53), (EN.Certificate.SharedKeys.v22325, maskMove19), (EN.Certificate.SharedKeys.v22841, maskMove42), (EN.Certificate.SharedKeys.v22883, maskMove20), (EN.Certificate.SharedKeys.v23009, maskMove54), (EN.Certificate.SharedKeys.v23075, maskMove23), (EN.Certificate.SharedKeys.v23368, maskMove44), (EN.Certificate.SharedKeys.v23419, maskMove24), (EN.Certificate.SharedKeys.v23727, maskMove55), (EN.Certificate.SharedKeys.v23775, maskMove27), (EN.Certificate.SharedKeys.v23930, maskMove46), (EN.Certificate.SharedKeys.v23954, maskMove28), (EN.Certificate.SharedKeys.v23982, maskMove56), (EN.Certificate.SharedKeys.v24015, maskMove31), (EN.Certificate.SharedKeys.v24051, maskMove48), (EN.Certificate.SharedKeys.v24096, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-71253) 67108864, #[(⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04633, maskMove0), (EN.Certificate.SharedKeys.v16478, maskMove57), (EN.Certificate.SharedKeys.v16634, maskMove5), (EN.Certificate.SharedKeys.v17808, maskMove35), (EN.Certificate.SharedKeys.v17886, maskMove6), (EN.Certificate.SharedKeys.v17820, maskMove50), (EN.Certificate.SharedKeys.v17893, maskMove7), (EN.Certificate.SharedKeys.v21587, maskMove36), (EN.Certificate.SharedKeys.v21608, maskMove8), (EN.Certificate.SharedKeys.v22353, maskMove58), (EN.Certificate.SharedKeys.v22392, maskMove13), (EN.Certificate.SharedKeys.v23004, maskMove39), (EN.Certificate.SharedKeys.v23070, maskMove14), (EN.Certificate.SharedKeys.v23009, maskMove52), (EN.Certificate.SharedKeys.v23075, maskMove15), (EN.Certificate.SharedKeys.v23368, maskMove40), (EN.Certificate.SharedKeys.v23419, maskMove16), (EN.Certificate.SharedKeys.v22353, maskMove59), (EN.Certificate.SharedKeys.v22392, maskMove21), (EN.Certificate.SharedKeys.v23004, maskMove43), (EN.Certificate.SharedKeys.v23070, maskMove22), (EN.Certificate.SharedKeys.v23009, maskMove54), (EN.Certificate.SharedKeys.v23075, maskMove23), (EN.Certificate.SharedKeys.v23368, maskMove44), (EN.Certificate.SharedKeys.v23419, maskMove24), (EN.Certificate.SharedKeys.v23799, maskMove60), (EN.Certificate.SharedKeys.v23833, maskMove29), (EN.Certificate.SharedKeys.v23979, maskMove47), (EN.Certificate.SharedKeys.v24012, maskMove30), (EN.Certificate.SharedKeys.v23982, maskMove56), (EN.Certificate.SharedKeys.v24015, maskMove31), (EN.Certificate.SharedKeys.v24051, maskMove48), (EN.Certificate.SharedKeys.v24096, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-605939) 33554432, #[(⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04632, maskMove61), (EN.Certificate.SharedKeys.v21665, maskMove62), (EN.Certificate.SharedKeys.v21731, maskMove9), (EN.Certificate.SharedKeys.v22268, maskMove37), (EN.Certificate.SharedKeys.v22323, maskMove10), (EN.Certificate.SharedKeys.v22270, maskMove51), (EN.Certificate.SharedKeys.v22325, maskMove11), (EN.Certificate.SharedKeys.v22841, maskMove38), (EN.Certificate.SharedKeys.v22883, maskMove12), (EN.Certificate.SharedKeys.v22353, maskMove58), (EN.Certificate.SharedKeys.v22392, maskMove13), (EN.Certificate.SharedKeys.v23004, maskMove39), (EN.Certificate.SharedKeys.v23070, maskMove14), (EN.Certificate.SharedKeys.v23009, maskMove52), (EN.Certificate.SharedKeys.v23075, maskMove15), (EN.Certificate.SharedKeys.v23368, maskMove40), (EN.Certificate.SharedKeys.v23419, maskMove16), (EN.Certificate.SharedKeys.v23545, maskMove63), (EN.Certificate.SharedKeys.v23572, maskMove25), (EN.Certificate.SharedKeys.v23725, maskMove45), (EN.Certificate.SharedKeys.v23773, maskMove26), (EN.Certificate.SharedKeys.v23727, maskMove55), (EN.Certificate.SharedKeys.v23775, maskMove27), (EN.Certificate.SharedKeys.v23930, maskMove46), (EN.Certificate.SharedKeys.v23954, maskMove28), (EN.Certificate.SharedKeys.v23799, maskMove60), (EN.Certificate.SharedKeys.v23833, maskMove29), (EN.Certificate.SharedKeys.v23979, maskMove47), (EN.Certificate.SharedKeys.v24012, maskMove30), (EN.Certificate.SharedKeys.v23982, maskMove56), (EN.Certificate.SharedKeys.v24015, maskMove31), (EN.Certificate.SharedKeys.v24051, maskMove48), (EN.Certificate.SharedKeys.v24096, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-605939) 33554432, #[(⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-7903171) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 5, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00637, maskMove64), (EN.Certificate.SharedKeys.v02275, maskMove65), (EN.Certificate.SharedKeys.v03014, maskMove66), (EN.Certificate.SharedKeys.v03014, maskMove67), (EN.Certificate.SharedKeys.v03485, maskMove68), (EN.Certificate.SharedKeys.v03120, maskMove69), (EN.Certificate.SharedKeys.v03570, maskMove70), (EN.Certificate.SharedKeys.v03570, maskMove71), (EN.Certificate.SharedKeys.v03732, maskMove72)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-112237) 16777216, #[(⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00646, maskMove73), (EN.Certificate.SharedKeys.v01583, maskMove74), (EN.Certificate.SharedKeys.v01809, maskMove75), (EN.Certificate.SharedKeys.v02866, maskMove76), (EN.Certificate.SharedKeys.v03395, maskMove77), (EN.Certificate.SharedKeys.v03014, maskMove66), (EN.Certificate.SharedKeys.v03485, maskMove68), (EN.Certificate.SharedKeys.v03570, maskMove70), (EN.Certificate.SharedKeys.v03732, maskMove72)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-112237) 16777216, #[(⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4163399) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 495, 0, 5, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00640, maskMove64), (EN.Certificate.SharedKeys.v02054, maskMove78), (EN.Certificate.SharedKeys.v02866, maskMove76), (EN.Certificate.SharedKeys.v02866, maskMove79), (EN.Certificate.SharedKeys.v03395, maskMove77), (EN.Certificate.SharedKeys.v03120, maskMove69), (EN.Certificate.SharedKeys.v03570, maskMove70), (EN.Certificate.SharedKeys.v03570, maskMove71), (EN.Certificate.SharedKeys.v03732, maskMove72)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-139463) 67108864, #[(⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02275, maskMove80), (EN.Certificate.SharedKeys.v04641, maskMove0), (EN.Certificate.SharedKeys.v06633, maskMove81), (EN.Certificate.SharedKeys.v06633, maskMove82), (EN.Certificate.SharedKeys.v09087, maskMove83), (EN.Certificate.SharedKeys.v06778, maskMove84), (EN.Certificate.SharedKeys.v09317, maskMove85), (EN.Certificate.SharedKeys.v09317, maskMove86), (EN.Certificate.SharedKeys.v12234, maskMove87), (EN.Certificate.SharedKeys.v12444, maskMove88), (EN.Certificate.SharedKeys.v12721, maskMove89), (EN.Certificate.SharedKeys.v12721, maskMove90), (EN.Certificate.SharedKeys.v13452, maskMove91), (EN.Certificate.SharedKeys.v13016, maskMove92), (EN.Certificate.SharedKeys.v13820, maskMove93), (EN.Certificate.SharedKeys.v13820, maskMove94), (EN.Certificate.SharedKeys.v14325, maskMove95)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (258055) 67108864, #[(⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02274, maskMove96), (EN.Certificate.SharedKeys.v05337, maskMove97), (EN.Certificate.SharedKeys.v06633, maskMove81), (EN.Certificate.SharedKeys.v07545, maskMove98), (EN.Certificate.SharedKeys.v09087, maskMove83), (EN.Certificate.SharedKeys.v08830, maskMove99), (EN.Certificate.SharedKeys.v09317, maskMove85), (EN.Certificate.SharedKeys.v12119, maskMove100), (EN.Certificate.SharedKeys.v12234, maskMove87), (EN.Certificate.SharedKeys.v09963, maskMove101), (EN.Certificate.SharedKeys.v12721, maskMove89), (EN.Certificate.SharedKeys.v11055, maskMove102), (EN.Certificate.SharedKeys.v13452, maskMove91), (EN.Certificate.SharedKeys.v13617, maskMove103), (EN.Certificate.SharedKeys.v13820, maskMove93), (EN.Certificate.SharedKeys.v14049, maskMove104), (EN.Certificate.SharedKeys.v14325, maskMove95)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (258055) 67108864, #[(⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1668513) 67108864, #[(⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02273, maskMove80), (EN.Certificate.SharedKeys.v05832, maskMove105), (EN.Certificate.SharedKeys.v06778, maskMove84), (EN.Certificate.SharedKeys.v08830, maskMove99), (EN.Certificate.SharedKeys.v09317, maskMove85), (EN.Certificate.SharedKeys.v08830, maskMove106), (EN.Certificate.SharedKeys.v09317, maskMove86), (EN.Certificate.SharedKeys.v12119, maskMove100), (EN.Certificate.SharedKeys.v12234, maskMove87), (EN.Certificate.SharedKeys.v12756, maskMove107), (EN.Certificate.SharedKeys.v13016, maskMove92), (EN.Certificate.SharedKeys.v13617, maskMove103), (EN.Certificate.SharedKeys.v13820, maskMove93), (EN.Certificate.SharedKeys.v13617, maskMove108), (EN.Certificate.SharedKeys.v13820, maskMove94), (EN.Certificate.SharedKeys.v14049, maskMove104), (EN.Certificate.SharedKeys.v14325, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3940109) 67108864, #[(⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02272, maskMove80), (EN.Certificate.SharedKeys.v08653, maskMove109), (EN.Certificate.SharedKeys.v12444, maskMove88), (EN.Certificate.SharedKeys.v09963, maskMove101), (EN.Certificate.SharedKeys.v12721, maskMove89), (EN.Certificate.SharedKeys.v09963, maskMove110), (EN.Certificate.SharedKeys.v12721, maskMove90), (EN.Certificate.SharedKeys.v11055, maskMove102), (EN.Certificate.SharedKeys.v13452, maskMove91), (EN.Certificate.SharedKeys.v12756, maskMove107), (EN.Certificate.SharedKeys.v13016, maskMove92), (EN.Certificate.SharedKeys.v13617, maskMove103), (EN.Certificate.SharedKeys.v13820, maskMove93), (EN.Certificate.SharedKeys.v13617, maskMove108), (EN.Certificate.SharedKeys.v13820, maskMove94), (EN.Certificate.SharedKeys.v14049, maskMove104), (EN.Certificate.SharedKeys.v14325, maskMove95)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4425059) 67108864, #[(⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04641, maskMove0), (EN.Certificate.SharedKeys.v16165, maskMove1), (EN.Certificate.SharedKeys.v16612, maskMove2), (EN.Certificate.SharedKeys.v16612, maskMove3), (EN.Certificate.SharedKeys.v17850, maskMove4), (EN.Certificate.SharedKeys.v16635, maskMove5), (EN.Certificate.SharedKeys.v17888, maskMove6), (EN.Certificate.SharedKeys.v17888, maskMove7), (EN.Certificate.SharedKeys.v21609, maskMove8), (EN.Certificate.SharedKeys.v21732, maskMove9), (EN.Certificate.SharedKeys.v22324, maskMove10), (EN.Certificate.SharedKeys.v22324, maskMove11), (EN.Certificate.SharedKeys.v22884, maskMove12), (EN.Certificate.SharedKeys.v22393, maskMove13), (EN.Certificate.SharedKeys.v23072, maskMove14), (EN.Certificate.SharedKeys.v23072, maskMove15), (EN.Certificate.SharedKeys.v23420, maskMove16), (EN.Certificate.SharedKeys.v21732, maskMove17), (EN.Certificate.SharedKeys.v22324, maskMove18), (EN.Certificate.SharedKeys.v22324, maskMove19), (EN.Certificate.SharedKeys.v22884, maskMove20), (EN.Certificate.SharedKeys.v22393, maskMove21), (EN.Certificate.SharedKeys.v23072, maskMove22), (EN.Certificate.SharedKeys.v23072, maskMove23), (EN.Certificate.SharedKeys.v23420, maskMove24), (EN.Certificate.SharedKeys.v23573, maskMove25), (EN.Certificate.SharedKeys.v23774, maskMove26), (EN.Certificate.SharedKeys.v23774, maskMove27), (EN.Certificate.SharedKeys.v23955, maskMove28), (EN.Certificate.SharedKeys.v23834, maskMove29), (EN.Certificate.SharedKeys.v24014, maskMove30), (EN.Certificate.SharedKeys.v24014, maskMove31), (EN.Certificate.SharedKeys.v24097, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows03648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove152 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1253479) 67108864, #[(⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04640, maskMove0), (EN.Certificate.SharedKeys.v16462, maskMove1), (EN.Certificate.SharedKeys.v16612, maskMove2), (EN.Certificate.SharedKeys.v17765, maskMove3), (EN.Certificate.SharedKeys.v17850, maskMove4), (EN.Certificate.SharedKeys.v17811, maskMove5), (EN.Certificate.SharedKeys.v17888, maskMove6), (EN.Certificate.SharedKeys.v21589, maskMove7), (EN.Certificate.SharedKeys.v21609, maskMove8), (EN.Certificate.SharedKeys.v22269, maskMove9), (EN.Certificate.SharedKeys.v22324, maskMove10), (EN.Certificate.SharedKeys.v22842, maskMove11), (EN.Certificate.SharedKeys.v22884, maskMove12), (EN.Certificate.SharedKeys.v23006, maskMove13), (EN.Certificate.SharedKeys.v23072, maskMove14), (EN.Certificate.SharedKeys.v23369, maskMove15), (EN.Certificate.SharedKeys.v23420, maskMove16), (EN.Certificate.SharedKeys.v22269, maskMove17), (EN.Certificate.SharedKeys.v22324, maskMove18), (EN.Certificate.SharedKeys.v22842, maskMove19), (EN.Certificate.SharedKeys.v22884, maskMove20), (EN.Certificate.SharedKeys.v23006, maskMove21), (EN.Certificate.SharedKeys.v23072, maskMove22), (EN.Certificate.SharedKeys.v23369, maskMove23), (EN.Certificate.SharedKeys.v23420, maskMove24), (EN.Certificate.SharedKeys.v23726, maskMove25), (EN.Certificate.SharedKeys.v23774, maskMove26), (EN.Certificate.SharedKeys.v23931, maskMove27), (EN.Certificate.SharedKeys.v23955, maskMove28), (EN.Certificate.SharedKeys.v23981, maskMove29), (EN.Certificate.SharedKeys.v24014, maskMove30), (EN.Certificate.SharedKeys.v24052, maskMove31), (EN.Certificate.SharedKeys.v24097, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (1253479) 67108864, #[(⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2462221) 33554432, #[(⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39411, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04639, maskMove33), (EN.Certificate.SharedKeys.v16479, maskMove34), (EN.Certificate.SharedKeys.v16635, maskMove35), (EN.Certificate.SharedKeys.v17811, maskMove5), (EN.Certificate.SharedKeys.v17888, maskMove6), (EN.Certificate.SharedKeys.v17811, maskMove36), (EN.Certificate.SharedKeys.v17888, maskMove37), (EN.Certificate.SharedKeys.v21589, maskMove7), (EN.Certificate.SharedKeys.v21609, maskMove8), (EN.Certificate.SharedKeys.v22354, maskMove38), (EN.Certificate.SharedKeys.v22393, maskMove39), (EN.Certificate.SharedKeys.v23006, maskMove13), (EN.Certificate.SharedKeys.v23072, maskMove14), (EN.Certificate.SharedKeys.v23006, maskMove40), (EN.Certificate.SharedKeys.v23072, maskMove41), (EN.Certificate.SharedKeys.v23369, maskMove15), (EN.Certificate.SharedKeys.v23420, maskMove16), (EN.Certificate.SharedKeys.v22354, maskMove42), (EN.Certificate.SharedKeys.v22393, maskMove43), (EN.Certificate.SharedKeys.v23006, maskMove21), (EN.Certificate.SharedKeys.v23072, maskMove22), (EN.Certificate.SharedKeys.v23006, maskMove44), (EN.Certificate.SharedKeys.v23072, maskMove45), (EN.Certificate.SharedKeys.v23369, maskMove23), (EN.Certificate.SharedKeys.v23420, maskMove24), (EN.Certificate.SharedKeys.v23800, maskMove46), (EN.Certificate.SharedKeys.v23834, maskMove47), (EN.Certificate.SharedKeys.v23981, maskMove29), (EN.Certificate.SharedKeys.v24014, maskMove30), (EN.Certificate.SharedKeys.v23981, maskMove48), (EN.Certificate.SharedKeys.v24014, maskMove49), (EN.Certificate.SharedKeys.v24052, maskMove31), (EN.Certificate.SharedKeys.v24097, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-506815) 16777216, #[(⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04638, maskMove50), (EN.Certificate.SharedKeys.v21666, maskMove51), (EN.Certificate.SharedKeys.v21732, maskMove52), (EN.Certificate.SharedKeys.v22269, maskMove9), (EN.Certificate.SharedKeys.v22324, maskMove10), (EN.Certificate.SharedKeys.v22269, maskMove53), (EN.Certificate.SharedKeys.v22324, maskMove54), (EN.Certificate.SharedKeys.v22842, maskMove11), (EN.Certificate.SharedKeys.v22884, maskMove12), (EN.Certificate.SharedKeys.v22354, maskMove38), (EN.Certificate.SharedKeys.v22393, maskMove39), (EN.Certificate.SharedKeys.v23006, maskMove13), (EN.Certificate.SharedKeys.v23072, maskMove14), (EN.Certificate.SharedKeys.v23006, maskMove40), (EN.Certificate.SharedKeys.v23072, maskMove41), (EN.Certificate.SharedKeys.v23369, maskMove15), (EN.Certificate.SharedKeys.v23420, maskMove16), (EN.Certificate.SharedKeys.v23546, maskMove55), (EN.Certificate.SharedKeys.v23573, maskMove56), (EN.Certificate.SharedKeys.v23726, maskMove25), (EN.Certificate.SharedKeys.v23774, maskMove26), (EN.Certificate.SharedKeys.v23726, maskMove57), (EN.Certificate.SharedKeys.v23774, maskMove58), (EN.Certificate.SharedKeys.v23931, maskMove27), (EN.Certificate.SharedKeys.v23955, maskMove28), (EN.Certificate.SharedKeys.v23800, maskMove46), (EN.Certificate.SharedKeys.v23834, maskMove47), (EN.Certificate.SharedKeys.v23981, maskMove29), (EN.Certificate.SharedKeys.v24014, maskMove30), (EN.Certificate.SharedKeys.v23981, maskMove48), (EN.Certificate.SharedKeys.v24014, maskMove49), (EN.Certificate.SharedKeys.v24052, maskMove31), (EN.Certificate.SharedKeys.v24097, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-506815) 16777216, #[(⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-650699) 16777216, #[(⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00689, maskMove59), (EN.Certificate.SharedKeys.v02291, maskMove60), (EN.Certificate.SharedKeys.v03284, maskMove61), (EN.Certificate.SharedKeys.v03355, maskMove62), (EN.Certificate.SharedKeys.v03651, maskMove63), (EN.Certificate.SharedKeys.v03355, maskMove64), (EN.Certificate.SharedKeys.v03651, maskMove65), (EN.Certificate.SharedKeys.v03717, maskMove66), (EN.Certificate.SharedKeys.v03765, maskMove67)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2207999) 67108864, #[(⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00692, maskMove59), (EN.Certificate.SharedKeys.v02286, maskMove68), (EN.Certificate.SharedKeys.v03284, maskMove61), (EN.Certificate.SharedKeys.v03344, maskMove69), (EN.Certificate.SharedKeys.v03651, maskMove63), (EN.Certificate.SharedKeys.v03344, maskMove70), (EN.Certificate.SharedKeys.v03651, maskMove65), (EN.Certificate.SharedKeys.v03707, maskMove71), (EN.Certificate.SharedKeys.v03765, maskMove67)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-130937) 16777216, #[(⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00688, maskMove72), (EN.Certificate.SharedKeys.v02397, maskMove73), (EN.Certificate.SharedKeys.v03344, maskMove69), (EN.Certificate.SharedKeys.v03355, maskMove62), (EN.Certificate.SharedKeys.v03651, maskMove63), (EN.Certificate.SharedKeys.v03513, maskMove74), (EN.Certificate.SharedKeys.v03707, maskMove71), (EN.Certificate.SharedKeys.v03717, maskMove66), (EN.Certificate.SharedKeys.v03765, maskMove67)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-130937) 16777216, #[(⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-821749) 33554432, #[(⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02291, maskMove68), (EN.Certificate.SharedKeys.v04646, maskMove75), (EN.Certificate.SharedKeys.v06816, maskMove76), (EN.Certificate.SharedKeys.v06861, maskMove77), (EN.Certificate.SharedKeys.v09363, maskMove78), (EN.Certificate.SharedKeys.v06861, maskMove79), (EN.Certificate.SharedKeys.v09363, maskMove80), (EN.Certificate.SharedKeys.v09407, maskMove81), (EN.Certificate.SharedKeys.v12239, maskMove82), (EN.Certificate.SharedKeys.v12475, maskMove83), (EN.Certificate.SharedKeys.v13194, maskMove84), (EN.Certificate.SharedKeys.v13239, maskMove85), (EN.Certificate.SharedKeys.v14108, maskMove86), (EN.Certificate.SharedKeys.v13239, maskMove87), (EN.Certificate.SharedKeys.v14108, maskMove88), (EN.Certificate.SharedKeys.v14176, maskMove89), (EN.Certificate.SharedKeys.v14424, maskMove90)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-386271) 33554432, #[(⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02290, maskMove68), (EN.Certificate.SharedKeys.v05887, maskMove91), (EN.Certificate.SharedKeys.v06816, maskMove76), (EN.Certificate.SharedKeys.v08914, maskMove92), (EN.Certificate.SharedKeys.v09363, maskMove78), (EN.Certificate.SharedKeys.v08914, maskMove93), (EN.Certificate.SharedKeys.v09363, maskMove80), (EN.Certificate.SharedKeys.v12142, maskMove94), (EN.Certificate.SharedKeys.v12239, maskMove82), (EN.Certificate.SharedKeys.v13033, maskMove95), (EN.Certificate.SharedKeys.v13194, maskMove84), (EN.Certificate.SharedKeys.v13832, maskMove96), (EN.Certificate.SharedKeys.v14108, maskMove86), (EN.Certificate.SharedKeys.v13832, maskMove97), (EN.Certificate.SharedKeys.v14108, maskMove88), (EN.Certificate.SharedKeys.v14332, maskMove98), (EN.Certificate.SharedKeys.v14424, maskMove90)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-590895) 67108864, #[(⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02289, maskMove99), (EN.Certificate.SharedKeys.v05911, maskMove100), (EN.Certificate.SharedKeys.v06861, maskMove77), (EN.Certificate.SharedKeys.v08914, maskMove92), (EN.Certificate.SharedKeys.v09363, maskMove78), (EN.Certificate.SharedKeys.v08975, maskMove101), (EN.Certificate.SharedKeys.v09407, maskMove81), (EN.Certificate.SharedKeys.v12142, maskMove94), (EN.Certificate.SharedKeys.v12239, maskMove82), (EN.Certificate.SharedKeys.v13061, maskMove102), (EN.Certificate.SharedKeys.v13239, maskMove85), (EN.Certificate.SharedKeys.v13832, maskMove96), (EN.Certificate.SharedKeys.v14108, maskMove86), (EN.Certificate.SharedKeys.v13900, maskMove103), (EN.Certificate.SharedKeys.v14176, maskMove89), (EN.Certificate.SharedKeys.v14332, maskMove98), (EN.Certificate.SharedKeys.v14424, maskMove90)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-590895) 67108864, #[(⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1031231) 67108864, #[(⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02288, maskMove68), (EN.Certificate.SharedKeys.v11986, maskMove104), (EN.Certificate.SharedKeys.v12475, maskMove83), (EN.Certificate.SharedKeys.v13033, maskMove95), (EN.Certificate.SharedKeys.v13194, maskMove84), (EN.Certificate.SharedKeys.v13061, maskMove102), (EN.Certificate.SharedKeys.v13239, maskMove85), (EN.Certificate.SharedKeys.v13832, maskMove96), (EN.Certificate.SharedKeys.v14108, maskMove86), (EN.Certificate.SharedKeys.v13061, maskMove105), (EN.Certificate.SharedKeys.v13239, maskMove87), (EN.Certificate.SharedKeys.v13832, maskMove97), (EN.Certificate.SharedKeys.v14108, maskMove88), (EN.Certificate.SharedKeys.v13900, maskMove103), (EN.Certificate.SharedKeys.v14176, maskMove89), (EN.Certificate.SharedKeys.v14332, maskMove98), (EN.Certificate.SharedKeys.v14424, maskMove90)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-189877) 4194304, #[(⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04646, maskMove75), (EN.Certificate.SharedKeys.v16166, maskMove106), (EN.Certificate.SharedKeys.v16641, maskMove107), (EN.Certificate.SharedKeys.v16648, maskMove108), (EN.Certificate.SharedKeys.v17895, maskMove109), (EN.Certificate.SharedKeys.v16648, maskMove110), (EN.Certificate.SharedKeys.v17895, maskMove111), (EN.Certificate.SharedKeys.v17902, maskMove112), (EN.Certificate.SharedKeys.v21610, maskMove113), (EN.Certificate.SharedKeys.v21739, maskMove114), (EN.Certificate.SharedKeys.v22444, maskMove115), (EN.Certificate.SharedKeys.v22452, maskMove116), (EN.Certificate.SharedKeys.v23127, maskMove117), (EN.Certificate.SharedKeys.v22452, maskMove118), (EN.Certificate.SharedKeys.v23127, maskMove119), (EN.Certificate.SharedKeys.v23138, maskMove120), (EN.Certificate.SharedKeys.v23455, maskMove121), (EN.Certificate.SharedKeys.v21739, maskMove122), (EN.Certificate.SharedKeys.v22444, maskMove123), (EN.Certificate.SharedKeys.v22452, maskMove124), (EN.Certificate.SharedKeys.v23127, maskMove125), (EN.Certificate.SharedKeys.v22452, maskMove126), (EN.Certificate.SharedKeys.v23127, maskMove127), (EN.Certificate.SharedKeys.v23138, maskMove128), (EN.Certificate.SharedKeys.v23455, maskMove129), (EN.Certificate.SharedKeys.v23595, maskMove130), (EN.Certificate.SharedKeys.v23879, maskMove131), (EN.Certificate.SharedKeys.v23886, maskMove132), (EN.Certificate.SharedKeys.v24061, maskMove133), (EN.Certificate.SharedKeys.v23886, maskMove134), (EN.Certificate.SharedKeys.v24061, maskMove135), (EN.Certificate.SharedKeys.v24071, maskMove136), (EN.Certificate.SharedKeys.v24117, maskMove137)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-654755) 67108864, #[(⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04645, maskMove75), (EN.Certificate.SharedKeys.v16485, maskMove138), (EN.Certificate.SharedKeys.v16641, maskMove107), (EN.Certificate.SharedKeys.v17823, maskMove139), (EN.Certificate.SharedKeys.v17895, maskMove109), (EN.Certificate.SharedKeys.v17823, maskMove140), (EN.Certificate.SharedKeys.v17895, maskMove111), (EN.Certificate.SharedKeys.v21593, maskMove141), (EN.Certificate.SharedKeys.v21610, maskMove113), (EN.Certificate.SharedKeys.v22396, maskMove142), (EN.Certificate.SharedKeys.v22444, maskMove115), (EN.Certificate.SharedKeys.v23076, maskMove143), (EN.Certificate.SharedKeys.v23127, maskMove117), (EN.Certificate.SharedKeys.v23076, maskMove144), (EN.Certificate.SharedKeys.v23127, maskMove119), (EN.Certificate.SharedKeys.v23421, maskMove145), (EN.Certificate.SharedKeys.v23455, maskMove121), (EN.Certificate.SharedKeys.v22396, maskMove146), (EN.Certificate.SharedKeys.v22444, maskMove123), (EN.Certificate.SharedKeys.v23076, maskMove147), (EN.Certificate.SharedKeys.v23127, maskMove125), (EN.Certificate.SharedKeys.v23076, maskMove148), (EN.Certificate.SharedKeys.v23127, maskMove127), (EN.Certificate.SharedKeys.v23421, maskMove149), (EN.Certificate.SharedKeys.v23455, maskMove129), (EN.Certificate.SharedKeys.v23837, maskMove150), (EN.Certificate.SharedKeys.v23879, maskMove131), (EN.Certificate.SharedKeys.v24016, maskMove151), (EN.Certificate.SharedKeys.v24061, maskMove133), (EN.Certificate.SharedKeys.v24016, maskMove152), (EN.Certificate.SharedKeys.v24061, maskMove135), (EN.Certificate.SharedKeys.v24098, maskMove153), (EN.Certificate.SharedKeys.v24117, maskMove137)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows03664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-353413) 67108864, #[(⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04644, maskMove0), (EN.Certificate.SharedKeys.v16491, maskMove1), (EN.Certificate.SharedKeys.v16648, maskMove2), (EN.Certificate.SharedKeys.v17823, maskMove3), (EN.Certificate.SharedKeys.v17895, maskMove4), (EN.Certificate.SharedKeys.v17832, maskMove5), (EN.Certificate.SharedKeys.v17902, maskMove6), (EN.Certificate.SharedKeys.v21593, maskMove7), (EN.Certificate.SharedKeys.v21610, maskMove8), (EN.Certificate.SharedKeys.v22404, maskMove9), (EN.Certificate.SharedKeys.v22452, maskMove10), (EN.Certificate.SharedKeys.v23076, maskMove11), (EN.Certificate.SharedKeys.v23127, maskMove12), (EN.Certificate.SharedKeys.v23087, maskMove13), (EN.Certificate.SharedKeys.v23138, maskMove14), (EN.Certificate.SharedKeys.v23421, maskMove15), (EN.Certificate.SharedKeys.v23455, maskMove16), (EN.Certificate.SharedKeys.v22404, maskMove17), (EN.Certificate.SharedKeys.v22452, maskMove18), (EN.Certificate.SharedKeys.v23076, maskMove19), (EN.Certificate.SharedKeys.v23127, maskMove20), (EN.Certificate.SharedKeys.v23087, maskMove21), (EN.Certificate.SharedKeys.v23138, maskMove22), (EN.Certificate.SharedKeys.v23421, maskMove23), (EN.Certificate.SharedKeys.v23455, maskMove24), (EN.Certificate.SharedKeys.v23844, maskMove25), (EN.Certificate.SharedKeys.v23886, maskMove26), (EN.Certificate.SharedKeys.v24016, maskMove27), (EN.Certificate.SharedKeys.v24061, maskMove28), (EN.Certificate.SharedKeys.v24026, maskMove29), (EN.Certificate.SharedKeys.v24071, maskMove30), (EN.Certificate.SharedKeys.v24098, maskMove31), (EN.Certificate.SharedKeys.v24117, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-353413) 67108864, #[(⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-325907) 33554432, #[(⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04643, maskMove33), (EN.Certificate.SharedKeys.v21672, maskMove34), (EN.Certificate.SharedKeys.v21739, maskMove35), (EN.Certificate.SharedKeys.v22396, maskMove36), (EN.Certificate.SharedKeys.v22444, maskMove37), (EN.Certificate.SharedKeys.v22404, maskMove9), (EN.Certificate.SharedKeys.v22452, maskMove10), (EN.Certificate.SharedKeys.v23076, maskMove11), (EN.Certificate.SharedKeys.v23127, maskMove12), (EN.Certificate.SharedKeys.v22404, maskMove38), (EN.Certificate.SharedKeys.v22452, maskMove39), (EN.Certificate.SharedKeys.v23076, maskMove40), (EN.Certificate.SharedKeys.v23127, maskMove41), (EN.Certificate.SharedKeys.v23087, maskMove13), (EN.Certificate.SharedKeys.v23138, maskMove14), (EN.Certificate.SharedKeys.v23421, maskMove15), (EN.Certificate.SharedKeys.v23455, maskMove16), (EN.Certificate.SharedKeys.v23574, maskMove42), (EN.Certificate.SharedKeys.v23595, maskMove43), (EN.Certificate.SharedKeys.v23837, maskMove44), (EN.Certificate.SharedKeys.v23879, maskMove45), (EN.Certificate.SharedKeys.v23844, maskMove25), (EN.Certificate.SharedKeys.v23886, maskMove26), (EN.Certificate.SharedKeys.v24016, maskMove27), (EN.Certificate.SharedKeys.v24061, maskMove28), (EN.Certificate.SharedKeys.v23844, maskMove46), (EN.Certificate.SharedKeys.v23886, maskMove47), (EN.Certificate.SharedKeys.v24016, maskMove48), (EN.Certificate.SharedKeys.v24061, maskMove49), (EN.Certificate.SharedKeys.v24026, maskMove29), (EN.Certificate.SharedKeys.v24071, maskMove30), (EN.Certificate.SharedKeys.v24098, maskMove31), (EN.Certificate.SharedKeys.v24117, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-325907) 33554432, #[(⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-402453) 4194304, #[(⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00716, maskMove50), (EN.Certificate.SharedKeys.v02307, maskMove51), (EN.Certificate.SharedKeys.v03306, maskMove52), (EN.Certificate.SharedKeys.v03306, maskMove53), (EN.Certificate.SharedKeys.v03664, maskMove54), (EN.Certificate.SharedKeys.v03371, maskMove55), (EN.Certificate.SharedKeys.v03685, maskMove56), (EN.Certificate.SharedKeys.v03685, maskMove57), (EN.Certificate.SharedKeys.v03778, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1722221) 33554432, #[(⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00715, maskMove59), (EN.Certificate.SharedKeys.v02338, maskMove60), (EN.Certificate.SharedKeys.v03306, maskMove52), (EN.Certificate.SharedKeys.v03402, maskMove61), (EN.Certificate.SharedKeys.v03664, maskMove54), (EN.Certificate.SharedKeys.v03452, maskMove62), (EN.Certificate.SharedKeys.v03685, maskMove56), (EN.Certificate.SharedKeys.v03735, maskMove63), (EN.Certificate.SharedKeys.v03778, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1722221) 33554432, #[(⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2081017) 33554432, #[(⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00714, maskMove50), (EN.Certificate.SharedKeys.v02414, maskMove64), (EN.Certificate.SharedKeys.v03371, maskMove55), (EN.Certificate.SharedKeys.v03452, maskMove62), (EN.Certificate.SharedKeys.v03685, maskMove56), (EN.Certificate.SharedKeys.v03452, maskMove65), (EN.Certificate.SharedKeys.v03685, maskMove57), (EN.Certificate.SharedKeys.v03735, maskMove63), (EN.Certificate.SharedKeys.v03778, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1880815) 67108864, #[(⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02307, maskMove51), (EN.Certificate.SharedKeys.v04651, maskMove66), (EN.Certificate.SharedKeys.v06823, maskMove67), (EN.Certificate.SharedKeys.v06823, maskMove68), (EN.Certificate.SharedKeys.v09368, maskMove69), (EN.Certificate.SharedKeys.v06867, maskMove70), (EN.Certificate.SharedKeys.v09375, maskMove71), (EN.Certificate.SharedKeys.v09375, maskMove72), (EN.Certificate.SharedKeys.v12244, maskMove73), (EN.Certificate.SharedKeys.v12480, maskMove74), (EN.Certificate.SharedKeys.v13201, maskMove75), (EN.Certificate.SharedKeys.v13201, maskMove76), (EN.Certificate.SharedKeys.v14114, maskMove77), (EN.Certificate.SharedKeys.v13245, maskMove78), (EN.Certificate.SharedKeys.v14121, maskMove79), (EN.Certificate.SharedKeys.v14121, maskMove80), (EN.Certificate.SharedKeys.v14430, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-752551) 67108864, #[(⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02306, maskMove82), (EN.Certificate.SharedKeys.v05894, maskMove83), (EN.Certificate.SharedKeys.v06823, maskMove67), (EN.Certificate.SharedKeys.v08920, maskMove84), (EN.Certificate.SharedKeys.v09368, maskMove69), (EN.Certificate.SharedKeys.v08927, maskMove85), (EN.Certificate.SharedKeys.v09375, maskMove71), (EN.Certificate.SharedKeys.v12148, maskMove86), (EN.Certificate.SharedKeys.v12244, maskMove73), (EN.Certificate.SharedKeys.v13040, maskMove87), (EN.Certificate.SharedKeys.v13201, maskMove75), (EN.Certificate.SharedKeys.v13838, maskMove88), (EN.Certificate.SharedKeys.v14114, maskMove77), (EN.Certificate.SharedKeys.v13845, maskMove89), (EN.Certificate.SharedKeys.v14121, maskMove79), (EN.Certificate.SharedKeys.v14338, maskMove90), (EN.Certificate.SharedKeys.v14430, maskMove81)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-752551) 67108864, #[(⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-266621) 33554432, #[(⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02305, maskMove51), (EN.Certificate.SharedKeys.v05917, maskMove91), (EN.Certificate.SharedKeys.v06867, maskMove70), (EN.Certificate.SharedKeys.v08927, maskMove85), (EN.Certificate.SharedKeys.v09375, maskMove71), (EN.Certificate.SharedKeys.v08927, maskMove92), (EN.Certificate.SharedKeys.v09375, maskMove72), (EN.Certificate.SharedKeys.v12148, maskMove86), (EN.Certificate.SharedKeys.v12244, maskMove73), (EN.Certificate.SharedKeys.v13067, maskMove93), (EN.Certificate.SharedKeys.v13245, maskMove78), (EN.Certificate.SharedKeys.v13845, maskMove89), (EN.Certificate.SharedKeys.v14121, maskMove79), (EN.Certificate.SharedKeys.v13845, maskMove94), (EN.Certificate.SharedKeys.v14121, maskMove80), (EN.Certificate.SharedKeys.v14338, maskMove90), (EN.Certificate.SharedKeys.v14430, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-630821) 33554432, #[(⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02304, maskMove51), (EN.Certificate.SharedKeys.v11992, maskMove95), (EN.Certificate.SharedKeys.v12480, maskMove74), (EN.Certificate.SharedKeys.v13040, maskMove87), (EN.Certificate.SharedKeys.v13201, maskMove75), (EN.Certificate.SharedKeys.v13040, maskMove96), (EN.Certificate.SharedKeys.v13201, maskMove76), (EN.Certificate.SharedKeys.v13838, maskMove88), (EN.Certificate.SharedKeys.v14114, maskMove77), (EN.Certificate.SharedKeys.v13067, maskMove93), (EN.Certificate.SharedKeys.v13245, maskMove78), (EN.Certificate.SharedKeys.v13845, maskMove89), (EN.Certificate.SharedKeys.v14121, maskMove79), (EN.Certificate.SharedKeys.v13845, maskMove94), (EN.Certificate.SharedKeys.v14121, maskMove80), (EN.Certificate.SharedKeys.v14338, maskMove90), (EN.Certificate.SharedKeys.v14430, maskMove81)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1613183) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04651, maskMove66), (EN.Certificate.SharedKeys.v16167, maskMove97), (EN.Certificate.SharedKeys.v16642, maskMove98), (EN.Certificate.SharedKeys.v16642, maskMove2), (EN.Certificate.SharedKeys.v17896, maskMove4), (EN.Certificate.SharedKeys.v16649, maskMove99), (EN.Certificate.SharedKeys.v17897, maskMove100), (EN.Certificate.SharedKeys.v17897, maskMove6), (EN.Certificate.SharedKeys.v21611, maskMove8), (EN.Certificate.SharedKeys.v21740, maskMove35), (EN.Certificate.SharedKeys.v22445, maskMove37), (EN.Certificate.SharedKeys.v22445, maskMove10), (EN.Certificate.SharedKeys.v23128, maskMove12), (EN.Certificate.SharedKeys.v22453, maskMove39), (EN.Certificate.SharedKeys.v23129, maskMove41), (EN.Certificate.SharedKeys.v23129, maskMove14), (EN.Certificate.SharedKeys.v23456, maskMove16), (EN.Certificate.SharedKeys.v21740, maskMove101), (EN.Certificate.SharedKeys.v22445, maskMove102), (EN.Certificate.SharedKeys.v22445, maskMove18), (EN.Certificate.SharedKeys.v23128, maskMove20), (EN.Certificate.SharedKeys.v22453, maskMove103), (EN.Certificate.SharedKeys.v23129, maskMove104), (EN.Certificate.SharedKeys.v23129, maskMove22), (EN.Certificate.SharedKeys.v23456, maskMove24), (EN.Certificate.SharedKeys.v23596, maskMove43), (EN.Certificate.SharedKeys.v23880, maskMove45), (EN.Certificate.SharedKeys.v23880, maskMove26), (EN.Certificate.SharedKeys.v24062, maskMove28), (EN.Certificate.SharedKeys.v23887, maskMove47), (EN.Certificate.SharedKeys.v24063, maskMove49), (EN.Certificate.SharedKeys.v24063, maskMove30), (EN.Certificate.SharedKeys.v24118, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (230141) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04650, maskMove105), (EN.Certificate.SharedKeys.v16486, maskMove106), (EN.Certificate.SharedKeys.v16642, maskMove98), (EN.Certificate.SharedKeys.v17824, maskMove3), (EN.Certificate.SharedKeys.v17896, maskMove4), (EN.Certificate.SharedKeys.v17825, maskMove107), (EN.Certificate.SharedKeys.v17897, maskMove100), (EN.Certificate.SharedKeys.v21594, maskMove7), (EN.Certificate.SharedKeys.v21611, maskMove8), (EN.Certificate.SharedKeys.v22397, maskMove36), (EN.Certificate.SharedKeys.v22445, maskMove37), (EN.Certificate.SharedKeys.v23077, maskMove11), (EN.Certificate.SharedKeys.v23128, maskMove12), (EN.Certificate.SharedKeys.v23078, maskMove40), (EN.Certificate.SharedKeys.v23129, maskMove41), (EN.Certificate.SharedKeys.v23422, maskMove15), (EN.Certificate.SharedKeys.v23456, maskMove16), (EN.Certificate.SharedKeys.v22397, maskMove108), (EN.Certificate.SharedKeys.v22445, maskMove102), (EN.Certificate.SharedKeys.v23077, maskMove19), (EN.Certificate.SharedKeys.v23128, maskMove20), (EN.Certificate.SharedKeys.v23078, maskMove109), (EN.Certificate.SharedKeys.v23129, maskMove104), (EN.Certificate.SharedKeys.v23422, maskMove23), (EN.Certificate.SharedKeys.v23456, maskMove24), (EN.Certificate.SharedKeys.v23838, maskMove44), (EN.Certificate.SharedKeys.v23880, maskMove45), (EN.Certificate.SharedKeys.v24017, maskMove27), (EN.Certificate.SharedKeys.v24062, maskMove28), (EN.Certificate.SharedKeys.v24018, maskMove48), (EN.Certificate.SharedKeys.v24063, maskMove49), (EN.Certificate.SharedKeys.v24099, maskMove31), (EN.Certificate.SharedKeys.v24118, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (230141) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows03680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1050847
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-562511) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04649, maskMove0), (EN.Certificate.SharedKeys.v16492, maskMove1), (EN.Certificate.SharedKeys.v16649, maskMove2), (EN.Certificate.SharedKeys.v17825, maskMove3), (EN.Certificate.SharedKeys.v17897, maskMove4), (EN.Certificate.SharedKeys.v17825, maskMove5), (EN.Certificate.SharedKeys.v17897, maskMove6), (EN.Certificate.SharedKeys.v21594, maskMove7), (EN.Certificate.SharedKeys.v21611, maskMove8), (EN.Certificate.SharedKeys.v22405, maskMove9), (EN.Certificate.SharedKeys.v22453, maskMove10), (EN.Certificate.SharedKeys.v23078, maskMove11), (EN.Certificate.SharedKeys.v23129, maskMove12), (EN.Certificate.SharedKeys.v23078, maskMove13), (EN.Certificate.SharedKeys.v23129, maskMove14), (EN.Certificate.SharedKeys.v23422, maskMove15), (EN.Certificate.SharedKeys.v23456, maskMove16), (EN.Certificate.SharedKeys.v22405, maskMove17), (EN.Certificate.SharedKeys.v22453, maskMove18), (EN.Certificate.SharedKeys.v23078, maskMove19), (EN.Certificate.SharedKeys.v23129, maskMove20), (EN.Certificate.SharedKeys.v23078, maskMove21), (EN.Certificate.SharedKeys.v23129, maskMove22), (EN.Certificate.SharedKeys.v23422, maskMove23), (EN.Certificate.SharedKeys.v23456, maskMove24), (EN.Certificate.SharedKeys.v23845, maskMove25), (EN.Certificate.SharedKeys.v23887, maskMove26), (EN.Certificate.SharedKeys.v24018, maskMove27), (EN.Certificate.SharedKeys.v24063, maskMove28), (EN.Certificate.SharedKeys.v24018, maskMove29), (EN.Certificate.SharedKeys.v24063, maskMove30), (EN.Certificate.SharedKeys.v24099, maskMove31), (EN.Certificate.SharedKeys.v24118, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-879289) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04648, maskMove33), (EN.Certificate.SharedKeys.v21673, maskMove34), (EN.Certificate.SharedKeys.v21740, maskMove35), (EN.Certificate.SharedKeys.v22397, maskMove36), (EN.Certificate.SharedKeys.v22445, maskMove37), (EN.Certificate.SharedKeys.v22397, maskMove38), (EN.Certificate.SharedKeys.v22445, maskMove39), (EN.Certificate.SharedKeys.v23077, maskMove40), (EN.Certificate.SharedKeys.v23128, maskMove41), (EN.Certificate.SharedKeys.v22405, maskMove9), (EN.Certificate.SharedKeys.v22453, maskMove10), (EN.Certificate.SharedKeys.v23078, maskMove11), (EN.Certificate.SharedKeys.v23129, maskMove12), (EN.Certificate.SharedKeys.v23078, maskMove13), (EN.Certificate.SharedKeys.v23129, maskMove14), (EN.Certificate.SharedKeys.v23422, maskMove15), (EN.Certificate.SharedKeys.v23456, maskMove16), (EN.Certificate.SharedKeys.v23575, maskMove42), (EN.Certificate.SharedKeys.v23596, maskMove43), (EN.Certificate.SharedKeys.v23838, maskMove44), (EN.Certificate.SharedKeys.v23880, maskMove45), (EN.Certificate.SharedKeys.v23838, maskMove46), (EN.Certificate.SharedKeys.v23880, maskMove47), (EN.Certificate.SharedKeys.v24017, maskMove48), (EN.Certificate.SharedKeys.v24062, maskMove49), (EN.Certificate.SharedKeys.v23845, maskMove25), (EN.Certificate.SharedKeys.v23887, maskMove26), (EN.Certificate.SharedKeys.v24018, maskMove27), (EN.Certificate.SharedKeys.v24063, maskMove28), (EN.Certificate.SharedKeys.v24018, maskMove29), (EN.Certificate.SharedKeys.v24063, maskMove30), (EN.Certificate.SharedKeys.v24099, maskMove31), (EN.Certificate.SharedKeys.v24118, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-879289) 67108864, #[(⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1038809) 67108864, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02323, maskMove50), (EN.Certificate.SharedKeys.v04657, maskMove0), (EN.Certificate.SharedKeys.v06835, maskMove51), (EN.Certificate.SharedKeys.v06881, maskMove52), (EN.Certificate.SharedKeys.v09381, maskMove53), (EN.Certificate.SharedKeys.v06881, maskMove54), (EN.Certificate.SharedKeys.v09381, maskMove55), (EN.Certificate.SharedKeys.v09418, maskMove56), (EN.Certificate.SharedKeys.v12249, maskMove57), (EN.Certificate.SharedKeys.v12455, maskMove58), (EN.Certificate.SharedKeys.v13207, maskMove59), (EN.Certificate.SharedKeys.v13252, maskMove60), (EN.Certificate.SharedKeys.v14128, maskMove61), (EN.Certificate.SharedKeys.v13252, maskMove62), (EN.Certificate.SharedKeys.v14128, maskMove63), (EN.Certificate.SharedKeys.v14182, maskMove64), (EN.Certificate.SharedKeys.v14436, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1123551) 67108864, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02322, maskMove50), (EN.Certificate.SharedKeys.v05900, maskMove66), (EN.Certificate.SharedKeys.v06835, maskMove51), (EN.Certificate.SharedKeys.v08934, maskMove67), (EN.Certificate.SharedKeys.v09381, maskMove53), (EN.Certificate.SharedKeys.v08934, maskMove68), (EN.Certificate.SharedKeys.v09381, maskMove55), (EN.Certificate.SharedKeys.v12154, maskMove69), (EN.Certificate.SharedKeys.v12249, maskMove57), (EN.Certificate.SharedKeys.v13046, maskMove70), (EN.Certificate.SharedKeys.v13207, maskMove59), (EN.Certificate.SharedKeys.v13852, maskMove71), (EN.Certificate.SharedKeys.v14128, maskMove61), (EN.Certificate.SharedKeys.v13852, maskMove72), (EN.Certificate.SharedKeys.v14128, maskMove63), (EN.Certificate.SharedKeys.v14344, maskMove73), (EN.Certificate.SharedKeys.v14436, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-747441) 33554432, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02321, maskMove74), (EN.Certificate.SharedKeys.v05924, maskMove75), (EN.Certificate.SharedKeys.v06881, maskMove52), (EN.Certificate.SharedKeys.v08934, maskMove67), (EN.Certificate.SharedKeys.v09381, maskMove53), (EN.Certificate.SharedKeys.v08981, maskMove76), (EN.Certificate.SharedKeys.v09418, maskMove56), (EN.Certificate.SharedKeys.v12154, maskMove69), (EN.Certificate.SharedKeys.v12249, maskMove57), (EN.Certificate.SharedKeys.v13074, maskMove77), (EN.Certificate.SharedKeys.v13252, maskMove60), (EN.Certificate.SharedKeys.v13852, maskMove71), (EN.Certificate.SharedKeys.v14128, maskMove61), (EN.Certificate.SharedKeys.v13906, maskMove78), (EN.Certificate.SharedKeys.v14182, maskMove64), (EN.Certificate.SharedKeys.v14344, maskMove73), (EN.Certificate.SharedKeys.v14436, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-747441) 33554432, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1037815) 67108864, #[(⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02320, maskMove50), (EN.Certificate.SharedKeys.v11957, maskMove79), (EN.Certificate.SharedKeys.v12455, maskMove58), (EN.Certificate.SharedKeys.v13046, maskMove70), (EN.Certificate.SharedKeys.v13207, maskMove59), (EN.Certificate.SharedKeys.v13074, maskMove77), (EN.Certificate.SharedKeys.v13252, maskMove60), (EN.Certificate.SharedKeys.v13852, maskMove71), (EN.Certificate.SharedKeys.v14128, maskMove61), (EN.Certificate.SharedKeys.v13074, maskMove80), (EN.Certificate.SharedKeys.v13252, maskMove62), (EN.Certificate.SharedKeys.v13852, maskMove72), (EN.Certificate.SharedKeys.v14128, maskMove63), (EN.Certificate.SharedKeys.v13906, maskMove78), (EN.Certificate.SharedKeys.v14182, maskMove64), (EN.Certificate.SharedKeys.v14344, maskMove73), (EN.Certificate.SharedKeys.v14436, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-256291) 16777216, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04657, maskMove0), (EN.Certificate.SharedKeys.v16168, maskMove81), (EN.Certificate.SharedKeys.v16644, maskMove82), (EN.Certificate.SharedKeys.v16651, maskMove83), (EN.Certificate.SharedKeys.v17898, maskMove84), (EN.Certificate.SharedKeys.v16651, maskMove2), (EN.Certificate.SharedKeys.v17898, maskMove4), (EN.Certificate.SharedKeys.v17904, maskMove6), (EN.Certificate.SharedKeys.v21612, maskMove8), (EN.Certificate.SharedKeys.v21734, maskMove35), (EN.Certificate.SharedKeys.v22446, maskMove37), (EN.Certificate.SharedKeys.v22454, maskMove39), (EN.Certificate.SharedKeys.v23130, maskMove41), (EN.Certificate.SharedKeys.v22454, maskMove10), (EN.Certificate.SharedKeys.v23130, maskMove12), (EN.Certificate.SharedKeys.v23139, maskMove14), (EN.Certificate.SharedKeys.v23457, maskMove16), (EN.Certificate.SharedKeys.v21741, maskMove85), (EN.Certificate.SharedKeys.v22447, maskMove86), (EN.Certificate.SharedKeys.v22455, maskMove87), (EN.Certificate.SharedKeys.v23131, maskMove88), (EN.Certificate.SharedKeys.v22455, maskMove18), (EN.Certificate.SharedKeys.v23131, maskMove20), (EN.Certificate.SharedKeys.v23140, maskMove22), (EN.Certificate.SharedKeys.v23458, maskMove24), (EN.Certificate.SharedKeys.v23597, maskMove43), (EN.Certificate.SharedKeys.v23881, maskMove45), (EN.Certificate.SharedKeys.v23888, maskMove47), (EN.Certificate.SharedKeys.v24064, maskMove49), (EN.Certificate.SharedKeys.v23888, maskMove26), (EN.Certificate.SharedKeys.v24064, maskMove28), (EN.Certificate.SharedKeys.v24072, maskMove30), (EN.Certificate.SharedKeys.v24119, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (132495) 33554432, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04656, maskMove0), (EN.Certificate.SharedKeys.v16487, maskMove89), (EN.Certificate.SharedKeys.v16644, maskMove82), (EN.Certificate.SharedKeys.v17826, maskMove90), (EN.Certificate.SharedKeys.v17898, maskMove84), (EN.Certificate.SharedKeys.v17826, maskMove3), (EN.Certificate.SharedKeys.v17898, maskMove4), (EN.Certificate.SharedKeys.v21595, maskMove7), (EN.Certificate.SharedKeys.v21612, maskMove8), (EN.Certificate.SharedKeys.v22398, maskMove36), (EN.Certificate.SharedKeys.v22446, maskMove37), (EN.Certificate.SharedKeys.v23079, maskMove40), (EN.Certificate.SharedKeys.v23130, maskMove41), (EN.Certificate.SharedKeys.v23079, maskMove11), (EN.Certificate.SharedKeys.v23130, maskMove12), (EN.Certificate.SharedKeys.v23423, maskMove15), (EN.Certificate.SharedKeys.v23457, maskMove16), (EN.Certificate.SharedKeys.v22399, maskMove91), (EN.Certificate.SharedKeys.v22447, maskMove86), (EN.Certificate.SharedKeys.v23080, maskMove92), (EN.Certificate.SharedKeys.v23131, maskMove88), (EN.Certificate.SharedKeys.v23080, maskMove19), (EN.Certificate.SharedKeys.v23131, maskMove20), (EN.Certificate.SharedKeys.v23424, maskMove23), (EN.Certificate.SharedKeys.v23458, maskMove24), (EN.Certificate.SharedKeys.v23839, maskMove44), (EN.Certificate.SharedKeys.v23881, maskMove45), (EN.Certificate.SharedKeys.v24019, maskMove48), (EN.Certificate.SharedKeys.v24064, maskMove49), (EN.Certificate.SharedKeys.v24019, maskMove27), (EN.Certificate.SharedKeys.v24064, maskMove28), (EN.Certificate.SharedKeys.v24100, maskMove31), (EN.Certificate.SharedKeys.v24119, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (186133) 67108864, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04655, maskMove93), (EN.Certificate.SharedKeys.v16493, maskMove94), (EN.Certificate.SharedKeys.v16651, maskMove83), (EN.Certificate.SharedKeys.v17826, maskMove90), (EN.Certificate.SharedKeys.v17898, maskMove84), (EN.Certificate.SharedKeys.v17833, maskMove5), (EN.Certificate.SharedKeys.v17904, maskMove6), (EN.Certificate.SharedKeys.v21595, maskMove7), (EN.Certificate.SharedKeys.v21612, maskMove8), (EN.Certificate.SharedKeys.v22406, maskMove38), (EN.Certificate.SharedKeys.v22454, maskMove39), (EN.Certificate.SharedKeys.v23079, maskMove40), (EN.Certificate.SharedKeys.v23130, maskMove41), (EN.Certificate.SharedKeys.v23088, maskMove13), (EN.Certificate.SharedKeys.v23139, maskMove14), (EN.Certificate.SharedKeys.v23423, maskMove15), (EN.Certificate.SharedKeys.v23457, maskMove16), (EN.Certificate.SharedKeys.v22407, maskMove95), (EN.Certificate.SharedKeys.v22455, maskMove87), (EN.Certificate.SharedKeys.v23080, maskMove92), (EN.Certificate.SharedKeys.v23131, maskMove88), (EN.Certificate.SharedKeys.v23089, maskMove21), (EN.Certificate.SharedKeys.v23140, maskMove22), (EN.Certificate.SharedKeys.v23424, maskMove23), (EN.Certificate.SharedKeys.v23458, maskMove24), (EN.Certificate.SharedKeys.v23846, maskMove46), (EN.Certificate.SharedKeys.v23888, maskMove47), (EN.Certificate.SharedKeys.v24019, maskMove48), (EN.Certificate.SharedKeys.v24064, maskMove49), (EN.Certificate.SharedKeys.v24027, maskMove29), (EN.Certificate.SharedKeys.v24072, maskMove30), (EN.Certificate.SharedKeys.v24100, maskMove31), (EN.Certificate.SharedKeys.v24119, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (186133) 67108864, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-104911) 67108864, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04654, maskMove0), (EN.Certificate.SharedKeys.v21668, maskMove34), (EN.Certificate.SharedKeys.v21734, maskMove35), (EN.Certificate.SharedKeys.v22398, maskMove36), (EN.Certificate.SharedKeys.v22446, maskMove37), (EN.Certificate.SharedKeys.v22406, maskMove38), (EN.Certificate.SharedKeys.v22454, maskMove39), (EN.Certificate.SharedKeys.v23079, maskMove40), (EN.Certificate.SharedKeys.v23130, maskMove41), (EN.Certificate.SharedKeys.v22406, maskMove9), (EN.Certificate.SharedKeys.v22454, maskMove10), (EN.Certificate.SharedKeys.v23079, maskMove11), (EN.Certificate.SharedKeys.v23130, maskMove12), (EN.Certificate.SharedKeys.v23088, maskMove13), (EN.Certificate.SharedKeys.v23139, maskMove14), (EN.Certificate.SharedKeys.v23423, maskMove15), (EN.Certificate.SharedKeys.v23457, maskMove16), (EN.Certificate.SharedKeys.v23576, maskMove42), (EN.Certificate.SharedKeys.v23597, maskMove43), (EN.Certificate.SharedKeys.v23839, maskMove44), (EN.Certificate.SharedKeys.v23881, maskMove45), (EN.Certificate.SharedKeys.v23846, maskMove46), (EN.Certificate.SharedKeys.v23888, maskMove47), (EN.Certificate.SharedKeys.v24019, maskMove48), (EN.Certificate.SharedKeys.v24064, maskMove49), (EN.Certificate.SharedKeys.v23846, maskMove25), (EN.Certificate.SharedKeys.v23888, maskMove26), (EN.Certificate.SharedKeys.v24019, maskMove27), (EN.Certificate.SharedKeys.v24064, maskMove28), (EN.Certificate.SharedKeys.v24027, maskMove29), (EN.Certificate.SharedKeys.v24072, maskMove30), (EN.Certificate.SharedKeys.v24100, maskMove31), (EN.Certificate.SharedKeys.v24119, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (28531) 33554432, #[(⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04653, maskMove0), (EN.Certificate.SharedKeys.v21674, maskMove96), (EN.Certificate.SharedKeys.v21741, maskMove85), (EN.Certificate.SharedKeys.v22399, maskMove91), (EN.Certificate.SharedKeys.v22447, maskMove86), (EN.Certificate.SharedKeys.v22407, maskMove95), (EN.Certificate.SharedKeys.v22455, maskMove87), (EN.Certificate.SharedKeys.v23080, maskMove92), (EN.Certificate.SharedKeys.v23131, maskMove88), (EN.Certificate.SharedKeys.v22407, maskMove17), (EN.Certificate.SharedKeys.v22455, maskMove18), (EN.Certificate.SharedKeys.v23080, maskMove19), (EN.Certificate.SharedKeys.v23131, maskMove20), (EN.Certificate.SharedKeys.v23089, maskMove21), (EN.Certificate.SharedKeys.v23140, maskMove22), (EN.Certificate.SharedKeys.v23424, maskMove23), (EN.Certificate.SharedKeys.v23458, maskMove24), (EN.Certificate.SharedKeys.v23576, maskMove42), (EN.Certificate.SharedKeys.v23597, maskMove43), (EN.Certificate.SharedKeys.v23839, maskMove44), (EN.Certificate.SharedKeys.v23881, maskMove45), (EN.Certificate.SharedKeys.v23846, maskMove46), (EN.Certificate.SharedKeys.v23888, maskMove47), (EN.Certificate.SharedKeys.v24019, maskMove48), (EN.Certificate.SharedKeys.v24064, maskMove49), (EN.Certificate.SharedKeys.v23846, maskMove25), (EN.Certificate.SharedKeys.v23888, maskMove26), (EN.Certificate.SharedKeys.v24019, maskMove27), (EN.Certificate.SharedKeys.v24064, maskMove28), (EN.Certificate.SharedKeys.v24027, maskMove29), (EN.Certificate.SharedKeys.v24072, maskMove30), (EN.Certificate.SharedKeys.v24100, maskMove31), (EN.Certificate.SharedKeys.v24119, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2681895) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00702, maskMove97), (EN.Certificate.SharedKeys.v02344, maskMove98), (EN.Certificate.SharedKeys.v03300, maskMove99), (EN.Certificate.SharedKeys.v03407, maskMove100), (EN.Certificate.SharedKeys.v03659, maskMove101), (EN.Certificate.SharedKeys.v03463, maskMove102), (EN.Certificate.SharedKeys.v03679, maskMove103), (EN.Certificate.SharedKeys.v03744, maskMove104), (EN.Certificate.SharedKeys.v03773, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-767391) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00711, maskMove97), (EN.Certificate.SharedKeys.v02301, maskMove50), (EN.Certificate.SharedKeys.v03295, maskMove106), (EN.Certificate.SharedKeys.v03300, maskMove99), (EN.Certificate.SharedKeys.v03659, maskMove101), (EN.Certificate.SharedKeys.v03361, maskMove107), (EN.Certificate.SharedKeys.v03670, maskMove108), (EN.Certificate.SharedKeys.v03679, maskMove103), (EN.Certificate.SharedKeys.v03773, maskMove105)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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
end
