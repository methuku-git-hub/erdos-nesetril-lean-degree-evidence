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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03520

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
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050843
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-31417) 33554432, #[(⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04576, maskMove0), (EN.Certificate.SharedKeys.v16439, maskMove1), (EN.Certificate.SharedKeys.v16582, maskMove2), (EN.Certificate.SharedKeys.v17753, maskMove3), (EN.Certificate.SharedKeys.v17826, maskMove4), (EN.Certificate.SharedKeys.v17788, maskMove5), (EN.Certificate.SharedKeys.v17869, maskMove6), (EN.Certificate.SharedKeys.v21574, maskMove7), (EN.Certificate.SharedKeys.v21595, maskMove8), (EN.Certificate.SharedKeys.v22228, maskMove9), (EN.Certificate.SharedKeys.v22283, maskMove10), (EN.Certificate.SharedKeys.v22811, maskMove11), (EN.Certificate.SharedKeys.v22853, maskMove12), (EN.Certificate.SharedKeys.v22957, maskMove13), (EN.Certificate.SharedKeys.v23023, maskMove14), (EN.Certificate.SharedKeys.v23330, maskMove15), (EN.Certificate.SharedKeys.v23381, maskMove16), (EN.Certificate.SharedKeys.v22229, maskMove17), (EN.Certificate.SharedKeys.v22284, maskMove18), (EN.Certificate.SharedKeys.v22812, maskMove19), (EN.Certificate.SharedKeys.v22854, maskMove20), (EN.Certificate.SharedKeys.v22958, maskMove21), (EN.Certificate.SharedKeys.v23024, maskMove22), (EN.Certificate.SharedKeys.v23331, maskMove23), (EN.Certificate.SharedKeys.v23382, maskMove24), (EN.Certificate.SharedKeys.v23691, maskMove25), (EN.Certificate.SharedKeys.v23739, maskMove26), (EN.Certificate.SharedKeys.v23915, maskMove27), (EN.Certificate.SharedKeys.v23939, maskMove28), (EN.Certificate.SharedKeys.v23958, maskMove29), (EN.Certificate.SharedKeys.v23991, maskMove30), (EN.Certificate.SharedKeys.v24041, maskMove31), (EN.Certificate.SharedKeys.v24086, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-113975) 16777216, #[(⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04575, maskMove0), (EN.Certificate.SharedKeys.v16445, maskMove33), (EN.Certificate.SharedKeys.v16589, maskMove34), (EN.Certificate.SharedKeys.v17753, maskMove3), (EN.Certificate.SharedKeys.v17826, maskMove4), (EN.Certificate.SharedKeys.v17795, maskMove35), (EN.Certificate.SharedKeys.v17875, maskMove36), (EN.Certificate.SharedKeys.v21574, maskMove7), (EN.Certificate.SharedKeys.v21595, maskMove8), (EN.Certificate.SharedKeys.v22236, maskMove37), (EN.Certificate.SharedKeys.v22291, maskMove38), (EN.Certificate.SharedKeys.v22811, maskMove11), (EN.Certificate.SharedKeys.v22853, maskMove12), (EN.Certificate.SharedKeys.v22966, maskMove39), (EN.Certificate.SharedKeys.v23032, maskMove40), (EN.Certificate.SharedKeys.v23330, maskMove15), (EN.Certificate.SharedKeys.v23381, maskMove16), (EN.Certificate.SharedKeys.v22237, maskMove41), (EN.Certificate.SharedKeys.v22292, maskMove42), (EN.Certificate.SharedKeys.v22812, maskMove19), (EN.Certificate.SharedKeys.v22854, maskMove20), (EN.Certificate.SharedKeys.v22967, maskMove43), (EN.Certificate.SharedKeys.v23033, maskMove44), (EN.Certificate.SharedKeys.v23331, maskMove23), (EN.Certificate.SharedKeys.v23382, maskMove24), (EN.Certificate.SharedKeys.v23698, maskMove45), (EN.Certificate.SharedKeys.v23746, maskMove46), (EN.Certificate.SharedKeys.v23915, maskMove27), (EN.Certificate.SharedKeys.v23939, maskMove28), (EN.Certificate.SharedKeys.v23966, maskMove47), (EN.Certificate.SharedKeys.v23999, maskMove48), (EN.Certificate.SharedKeys.v24041, maskMove31), (EN.Certificate.SharedKeys.v24086, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1346987) 33554432, #[(⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04574, maskMove0), (EN.Certificate.SharedKeys.v16468, maskMove49), (EN.Certificate.SharedKeys.v16619, maskMove50), (EN.Certificate.SharedKeys.v17788, maskMove5), (EN.Certificate.SharedKeys.v17869, maskMove6), (EN.Certificate.SharedKeys.v17795, maskMove35), (EN.Certificate.SharedKeys.v17875, maskMove36), (EN.Certificate.SharedKeys.v21574, maskMove7), (EN.Certificate.SharedKeys.v21595, maskMove8), (EN.Certificate.SharedKeys.v22328, maskMove51), (EN.Certificate.SharedKeys.v22367, maskMove52), (EN.Certificate.SharedKeys.v22957, maskMove13), (EN.Certificate.SharedKeys.v23023, maskMove14), (EN.Certificate.SharedKeys.v22966, maskMove39), (EN.Certificate.SharedKeys.v23032, maskMove40), (EN.Certificate.SharedKeys.v23330, maskMove15), (EN.Certificate.SharedKeys.v23381, maskMove16), (EN.Certificate.SharedKeys.v22329, maskMove53), (EN.Certificate.SharedKeys.v22368, maskMove54), (EN.Certificate.SharedKeys.v22958, maskMove21), (EN.Certificate.SharedKeys.v23024, maskMove22), (EN.Certificate.SharedKeys.v22967, maskMove43), (EN.Certificate.SharedKeys.v23033, maskMove44), (EN.Certificate.SharedKeys.v23331, maskMove23), (EN.Certificate.SharedKeys.v23382, maskMove24), (EN.Certificate.SharedKeys.v23778, maskMove55), (EN.Certificate.SharedKeys.v23812, maskMove56), (EN.Certificate.SharedKeys.v23958, maskMove29), (EN.Certificate.SharedKeys.v23991, maskMove30), (EN.Certificate.SharedKeys.v23966, maskMove47), (EN.Certificate.SharedKeys.v23999, maskMove48), (EN.Certificate.SharedKeys.v24041, maskMove31), (EN.Certificate.SharedKeys.v24086, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (868423) 67108864, #[(⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04573, maskMove0), (EN.Certificate.SharedKeys.v21644, maskMove57), (EN.Certificate.SharedKeys.v21709, maskMove58), (EN.Certificate.SharedKeys.v22228, maskMove9), (EN.Certificate.SharedKeys.v22283, maskMove10), (EN.Certificate.SharedKeys.v22236, maskMove37), (EN.Certificate.SharedKeys.v22291, maskMove38), (EN.Certificate.SharedKeys.v22811, maskMove11), (EN.Certificate.SharedKeys.v22853, maskMove12), (EN.Certificate.SharedKeys.v22328, maskMove51), (EN.Certificate.SharedKeys.v22367, maskMove52), (EN.Certificate.SharedKeys.v22957, maskMove13), (EN.Certificate.SharedKeys.v23023, maskMove14), (EN.Certificate.SharedKeys.v22966, maskMove39), (EN.Certificate.SharedKeys.v23032, maskMove40), (EN.Certificate.SharedKeys.v23330, maskMove15), (EN.Certificate.SharedKeys.v23381, maskMove16), (EN.Certificate.SharedKeys.v23528, maskMove59), (EN.Certificate.SharedKeys.v23555, maskMove60), (EN.Certificate.SharedKeys.v23691, maskMove25), (EN.Certificate.SharedKeys.v23739, maskMove26), (EN.Certificate.SharedKeys.v23698, maskMove45), (EN.Certificate.SharedKeys.v23746, maskMove46), (EN.Certificate.SharedKeys.v23915, maskMove27), (EN.Certificate.SharedKeys.v23939, maskMove28), (EN.Certificate.SharedKeys.v23778, maskMove55), (EN.Certificate.SharedKeys.v23812, maskMove56), (EN.Certificate.SharedKeys.v23958, maskMove29), (EN.Certificate.SharedKeys.v23991, maskMove30), (EN.Certificate.SharedKeys.v23966, maskMove47), (EN.Certificate.SharedKeys.v23999, maskMove48), (EN.Certificate.SharedKeys.v24041, maskMove31), (EN.Certificate.SharedKeys.v24086, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-715455) 16777216, #[(⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04572, maskMove0), (EN.Certificate.SharedKeys.v21651, maskMove61), (EN.Certificate.SharedKeys.v21717, maskMove62), (EN.Certificate.SharedKeys.v22229, maskMove17), (EN.Certificate.SharedKeys.v22284, maskMove18), (EN.Certificate.SharedKeys.v22237, maskMove41), (EN.Certificate.SharedKeys.v22292, maskMove42), (EN.Certificate.SharedKeys.v22812, maskMove19), (EN.Certificate.SharedKeys.v22854, maskMove20), (EN.Certificate.SharedKeys.v22329, maskMove53), (EN.Certificate.SharedKeys.v22368, maskMove54), (EN.Certificate.SharedKeys.v22958, maskMove21), (EN.Certificate.SharedKeys.v23024, maskMove22), (EN.Certificate.SharedKeys.v22967, maskMove43), (EN.Certificate.SharedKeys.v23033, maskMove44), (EN.Certificate.SharedKeys.v23331, maskMove23), (EN.Certificate.SharedKeys.v23382, maskMove24), (EN.Certificate.SharedKeys.v23528, maskMove59), (EN.Certificate.SharedKeys.v23555, maskMove60), (EN.Certificate.SharedKeys.v23691, maskMove25), (EN.Certificate.SharedKeys.v23739, maskMove26), (EN.Certificate.SharedKeys.v23698, maskMove45), (EN.Certificate.SharedKeys.v23746, maskMove46), (EN.Certificate.SharedKeys.v23915, maskMove27), (EN.Certificate.SharedKeys.v23939, maskMove28), (EN.Certificate.SharedKeys.v23778, maskMove55), (EN.Certificate.SharedKeys.v23812, maskMove56), (EN.Certificate.SharedKeys.v23958, maskMove29), (EN.Certificate.SharedKeys.v23991, maskMove30), (EN.Certificate.SharedKeys.v23966, maskMove47), (EN.Certificate.SharedKeys.v23999, maskMove48), (EN.Certificate.SharedKeys.v24041, maskMove31), (EN.Certificate.SharedKeys.v24086, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-148991) 16777216, #[(⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00549, maskMove63), (EN.Certificate.SharedKeys.v02106, maskMove64), (EN.Certificate.SharedKeys.v02813, maskMove65), (EN.Certificate.SharedKeys.v02870, maskMove66), (EN.Certificate.SharedKeys.v03295, maskMove67), (EN.Certificate.SharedKeys.v03217, maskMove68), (EN.Certificate.SharedKeys.v03553, maskMove69), (EN.Certificate.SharedKeys.v03566, maskMove70), (EN.Certificate.SharedKeys.v03670, maskMove71)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1697249) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00565, maskMove63), (EN.Certificate.SharedKeys.v01471, maskMove72), (EN.Certificate.SharedKeys.v01765, maskMove73), (EN.Certificate.SharedKeys.v02813, maskMove65), (EN.Certificate.SharedKeys.v03295, maskMove67), (EN.Certificate.SharedKeys.v02842, maskMove74), (EN.Certificate.SharedKeys.v03309, maskMove75), (EN.Certificate.SharedKeys.v03553, maskMove69), (EN.Certificate.SharedKeys.v03670, maskMove71)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1488455) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00555, maskMove63), (EN.Certificate.SharedKeys.v01508, maskMove76), (EN.Certificate.SharedKeys.v01765, maskMove73), (EN.Certificate.SharedKeys.v02870, maskMove66), (EN.Certificate.SharedKeys.v03295, maskMove67), (EN.Certificate.SharedKeys.v02884, maskMove77), (EN.Certificate.SharedKeys.v03309, maskMove75), (EN.Certificate.SharedKeys.v03566, maskMove70), (EN.Certificate.SharedKeys.v03670, maskMove71)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-379075) 16777216, #[(⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00548, maskMove63), (EN.Certificate.SharedKeys.v02223, maskMove78), (EN.Certificate.SharedKeys.v02842, maskMove74), (EN.Certificate.SharedKeys.v02884, maskMove77), (EN.Certificate.SharedKeys.v03309, maskMove75), (EN.Certificate.SharedKeys.v03217, maskMove68), (EN.Certificate.SharedKeys.v03553, maskMove69), (EN.Certificate.SharedKeys.v03566, maskMove70), (EN.Certificate.SharedKeys.v03670, maskMove71)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-932003) 33554432, #[(⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02106, maskMove79), (EN.Certificate.SharedKeys.v04583, maskMove0), (EN.Certificate.SharedKeys.v06437, maskMove80), (EN.Certificate.SharedKeys.v06486, maskMove81), (EN.Certificate.SharedKeys.v08941, maskMove82), (EN.Certificate.SharedKeys.v06709, maskMove83), (EN.Certificate.SharedKeys.v09209, maskMove84), (EN.Certificate.SharedKeys.v09250, maskMove85), (EN.Certificate.SharedKeys.v12161, maskMove86), (EN.Certificate.SharedKeys.v12394, maskMove87), (EN.Certificate.SharedKeys.v12597, maskMove88), (EN.Certificate.SharedKeys.v12618, maskMove89), (EN.Certificate.SharedKeys.v13398, maskMove90), (EN.Certificate.SharedKeys.v12928, maskMove91), (EN.Certificate.SharedKeys.v13714, maskMove92), (EN.Certificate.SharedKeys.v13761, maskMove93), (EN.Certificate.SharedKeys.v14266, maskMove94)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1146175) 67108864, #[(⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02105, maskMove79), (EN.Certificate.SharedKeys.v05225, maskMove95), (EN.Certificate.SharedKeys.v06437, maskMove80), (EN.Certificate.SharedKeys.v07482, maskMove96), (EN.Certificate.SharedKeys.v08941, maskMove82), (EN.Certificate.SharedKeys.v08690, maskMove97), (EN.Certificate.SharedKeys.v09209, maskMove84), (EN.Certificate.SharedKeys.v12041, maskMove98), (EN.Certificate.SharedKeys.v12161, maskMove86), (EN.Certificate.SharedKeys.v09809, maskMove99), (EN.Certificate.SharedKeys.v12597, maskMove88), (EN.Certificate.SharedKeys.v10979, maskMove100), (EN.Certificate.SharedKeys.v13398, maskMove90), (EN.Certificate.SharedKeys.v13511, maskMove101), (EN.Certificate.SharedKeys.v13714, maskMove92), (EN.Certificate.SharedKeys.v13990, maskMove102), (EN.Certificate.SharedKeys.v14266, maskMove94)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-194197) 67108864, #[(⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02104, maskMove79), (EN.Certificate.SharedKeys.v05288, maskMove103), (EN.Certificate.SharedKeys.v06486, maskMove81), (EN.Certificate.SharedKeys.v07482, maskMove96), (EN.Certificate.SharedKeys.v08941, maskMove82), (EN.Certificate.SharedKeys.v08739, maskMove104), (EN.Certificate.SharedKeys.v09250, maskMove85), (EN.Certificate.SharedKeys.v12041, maskMove98), (EN.Certificate.SharedKeys.v12161, maskMove86), (EN.Certificate.SharedKeys.v09830, maskMove105), (EN.Certificate.SharedKeys.v12618, maskMove89), (EN.Certificate.SharedKeys.v10979, maskMove100), (EN.Certificate.SharedKeys.v13398, maskMove90), (EN.Certificate.SharedKeys.v13558, maskMove106), (EN.Certificate.SharedKeys.v13761, maskMove93), (EN.Certificate.SharedKeys.v13990, maskMove102), (EN.Certificate.SharedKeys.v14266, maskMove94)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1076967) 33554432, #[(⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02103, maskMove79), (EN.Certificate.SharedKeys.v05863, maskMove107), (EN.Certificate.SharedKeys.v06709, maskMove83), (EN.Certificate.SharedKeys.v08690, maskMove97), (EN.Certificate.SharedKeys.v09209, maskMove84), (EN.Certificate.SharedKeys.v08739, maskMove104), (EN.Certificate.SharedKeys.v09250, maskMove85), (EN.Certificate.SharedKeys.v12041, maskMove98), (EN.Certificate.SharedKeys.v12161, maskMove86), (EN.Certificate.SharedKeys.v12795, maskMove108), (EN.Certificate.SharedKeys.v12928, maskMove91), (EN.Certificate.SharedKeys.v13511, maskMove101), (EN.Certificate.SharedKeys.v13714, maskMove92), (EN.Certificate.SharedKeys.v13558, maskMove106), (EN.Certificate.SharedKeys.v13761, maskMove93), (EN.Certificate.SharedKeys.v13990, maskMove102), (EN.Certificate.SharedKeys.v14266, maskMove94)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-634391) 67108864, #[(⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02102, maskMove79), (EN.Certificate.SharedKeys.v08605, maskMove109), (EN.Certificate.SharedKeys.v12394, maskMove87), (EN.Certificate.SharedKeys.v09809, maskMove99), (EN.Certificate.SharedKeys.v12597, maskMove88), (EN.Certificate.SharedKeys.v09830, maskMove105), (EN.Certificate.SharedKeys.v12618, maskMove89), (EN.Certificate.SharedKeys.v10979, maskMove100), (EN.Certificate.SharedKeys.v13398, maskMove90), (EN.Certificate.SharedKeys.v12795, maskMove108), (EN.Certificate.SharedKeys.v12928, maskMove91), (EN.Certificate.SharedKeys.v13511, maskMove101), (EN.Certificate.SharedKeys.v13714, maskMove92), (EN.Certificate.SharedKeys.v13558, maskMove106), (EN.Certificate.SharedKeys.v13761, maskMove93), (EN.Certificate.SharedKeys.v13990, maskMove102), (EN.Certificate.SharedKeys.v14266, maskMove94)]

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
  replayPatternAt 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-166011) 67108864, #[(⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04583, maskMove0), (EN.Certificate.SharedKeys.v16155, maskMove110), (EN.Certificate.SharedKeys.v16583, maskMove2), (EN.Certificate.SharedKeys.v16590, maskMove34), (EN.Certificate.SharedKeys.v17827, maskMove4), (EN.Certificate.SharedKeys.v16623, maskMove50), (EN.Certificate.SharedKeys.v17871, maskMove6), (EN.Certificate.SharedKeys.v17877, maskMove36), (EN.Certificate.SharedKeys.v21596, maskMove8), (EN.Certificate.SharedKeys.v21719, maskMove58), (EN.Certificate.SharedKeys.v22287, maskMove10), (EN.Certificate.SharedKeys.v22295, maskMove38), (EN.Certificate.SharedKeys.v22858, maskMove12), (EN.Certificate.SharedKeys.v22373, maskMove52), (EN.Certificate.SharedKeys.v23029, maskMove14), (EN.Certificate.SharedKeys.v23038, maskMove40), (EN.Certificate.SharedKeys.v23387, maskMove16), (EN.Certificate.SharedKeys.v21719, maskMove62), (EN.Certificate.SharedKeys.v22287, maskMove18), (EN.Certificate.SharedKeys.v22295, maskMove42), (EN.Certificate.SharedKeys.v22858, maskMove20), (EN.Certificate.SharedKeys.v22373, maskMove54), (EN.Certificate.SharedKeys.v23029, maskMove22), (EN.Certificate.SharedKeys.v23038, maskMove44), (EN.Certificate.SharedKeys.v23387, maskMove24), (EN.Certificate.SharedKeys.v23557, maskMove60), (EN.Certificate.SharedKeys.v23742, maskMove26), (EN.Certificate.SharedKeys.v23749, maskMove46), (EN.Certificate.SharedKeys.v23943, maskMove28), (EN.Certificate.SharedKeys.v23817, maskMove56), (EN.Certificate.SharedKeys.v23996, maskMove30), (EN.Certificate.SharedKeys.v24003, maskMove48), (EN.Certificate.SharedKeys.v24087, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-130745) 67108864, #[(⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04582, maskMove0), (EN.Certificate.SharedKeys.v16440, maskMove1), (EN.Certificate.SharedKeys.v16583, maskMove2), (EN.Certificate.SharedKeys.v17754, maskMove3), (EN.Certificate.SharedKeys.v17827, maskMove4), (EN.Certificate.SharedKeys.v17790, maskMove5), (EN.Certificate.SharedKeys.v17871, maskMove6), (EN.Certificate.SharedKeys.v21575, maskMove7), (EN.Certificate.SharedKeys.v21596, maskMove8), (EN.Certificate.SharedKeys.v22232, maskMove9), (EN.Certificate.SharedKeys.v22287, maskMove10), (EN.Certificate.SharedKeys.v22816, maskMove11), (EN.Certificate.SharedKeys.v22858, maskMove12), (EN.Certificate.SharedKeys.v22963, maskMove13), (EN.Certificate.SharedKeys.v23029, maskMove14), (EN.Certificate.SharedKeys.v23336, maskMove15), (EN.Certificate.SharedKeys.v23387, maskMove16), (EN.Certificate.SharedKeys.v22232, maskMove17), (EN.Certificate.SharedKeys.v22287, maskMove18), (EN.Certificate.SharedKeys.v22816, maskMove19), (EN.Certificate.SharedKeys.v22858, maskMove20), (EN.Certificate.SharedKeys.v22963, maskMove21), (EN.Certificate.SharedKeys.v23029, maskMove22), (EN.Certificate.SharedKeys.v23336, maskMove23), (EN.Certificate.SharedKeys.v23387, maskMove24), (EN.Certificate.SharedKeys.v23694, maskMove25), (EN.Certificate.SharedKeys.v23742, maskMove26), (EN.Certificate.SharedKeys.v23919, maskMove27), (EN.Certificate.SharedKeys.v23943, maskMove28), (EN.Certificate.SharedKeys.v23963, maskMove29), (EN.Certificate.SharedKeys.v23996, maskMove30), (EN.Certificate.SharedKeys.v24042, maskMove31), (EN.Certificate.SharedKeys.v24087, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows03520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03536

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
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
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
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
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
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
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
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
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
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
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
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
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
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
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
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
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
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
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
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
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
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-391749) 67108864, #[(⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04581, maskMove0), (EN.Certificate.SharedKeys.v16446, maskMove1), (EN.Certificate.SharedKeys.v16590, maskMove2), (EN.Certificate.SharedKeys.v17754, maskMove3), (EN.Certificate.SharedKeys.v17827, maskMove4), (EN.Certificate.SharedKeys.v17797, maskMove5), (EN.Certificate.SharedKeys.v17877, maskMove6), (EN.Certificate.SharedKeys.v21575, maskMove7), (EN.Certificate.SharedKeys.v21596, maskMove8), (EN.Certificate.SharedKeys.v22240, maskMove9), (EN.Certificate.SharedKeys.v22295, maskMove10), (EN.Certificate.SharedKeys.v22816, maskMove11), (EN.Certificate.SharedKeys.v22858, maskMove12), (EN.Certificate.SharedKeys.v22972, maskMove13), (EN.Certificate.SharedKeys.v23038, maskMove14), (EN.Certificate.SharedKeys.v23336, maskMove15), (EN.Certificate.SharedKeys.v23387, maskMove16), (EN.Certificate.SharedKeys.v22240, maskMove17), (EN.Certificate.SharedKeys.v22295, maskMove18), (EN.Certificate.SharedKeys.v22816, maskMove19), (EN.Certificate.SharedKeys.v22858, maskMove20), (EN.Certificate.SharedKeys.v22972, maskMove21), (EN.Certificate.SharedKeys.v23038, maskMove22), (EN.Certificate.SharedKeys.v23336, maskMove23), (EN.Certificate.SharedKeys.v23387, maskMove24), (EN.Certificate.SharedKeys.v23701, maskMove25), (EN.Certificate.SharedKeys.v23749, maskMove26), (EN.Certificate.SharedKeys.v23919, maskMove27), (EN.Certificate.SharedKeys.v23943, maskMove28), (EN.Certificate.SharedKeys.v23970, maskMove29), (EN.Certificate.SharedKeys.v24003, maskMove30), (EN.Certificate.SharedKeys.v24042, maskMove31), (EN.Certificate.SharedKeys.v24087, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-85135) 67108864, #[(⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04580, maskMove0), (EN.Certificate.SharedKeys.v16472, maskMove33), (EN.Certificate.SharedKeys.v16623, maskMove34), (EN.Certificate.SharedKeys.v17790, maskMove35), (EN.Certificate.SharedKeys.v17871, maskMove36), (EN.Certificate.SharedKeys.v17797, maskMove5), (EN.Certificate.SharedKeys.v17877, maskMove6), (EN.Certificate.SharedKeys.v21575, maskMove7), (EN.Certificate.SharedKeys.v21596, maskMove8), (EN.Certificate.SharedKeys.v22334, maskMove37), (EN.Certificate.SharedKeys.v22373, maskMove38), (EN.Certificate.SharedKeys.v22963, maskMove39), (EN.Certificate.SharedKeys.v23029, maskMove40), (EN.Certificate.SharedKeys.v22972, maskMove13), (EN.Certificate.SharedKeys.v23038, maskMove14), (EN.Certificate.SharedKeys.v23336, maskMove15), (EN.Certificate.SharedKeys.v23387, maskMove16), (EN.Certificate.SharedKeys.v22334, maskMove41), (EN.Certificate.SharedKeys.v22373, maskMove42), (EN.Certificate.SharedKeys.v22963, maskMove43), (EN.Certificate.SharedKeys.v23029, maskMove44), (EN.Certificate.SharedKeys.v22972, maskMove21), (EN.Certificate.SharedKeys.v23038, maskMove22), (EN.Certificate.SharedKeys.v23336, maskMove23), (EN.Certificate.SharedKeys.v23387, maskMove24), (EN.Certificate.SharedKeys.v23783, maskMove45), (EN.Certificate.SharedKeys.v23817, maskMove46), (EN.Certificate.SharedKeys.v23963, maskMove47), (EN.Certificate.SharedKeys.v23996, maskMove48), (EN.Certificate.SharedKeys.v23970, maskMove29), (EN.Certificate.SharedKeys.v24003, maskMove30), (EN.Certificate.SharedKeys.v24042, maskMove31), (EN.Certificate.SharedKeys.v24087, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-94195) 33554432, #[(⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04579, maskMove49), (EN.Certificate.SharedKeys.v21653, maskMove50), (EN.Certificate.SharedKeys.v21719, maskMove51), (EN.Certificate.SharedKeys.v22232, maskMove52), (EN.Certificate.SharedKeys.v22287, maskMove53), (EN.Certificate.SharedKeys.v22240, maskMove9), (EN.Certificate.SharedKeys.v22295, maskMove10), (EN.Certificate.SharedKeys.v22816, maskMove11), (EN.Certificate.SharedKeys.v22858, maskMove12), (EN.Certificate.SharedKeys.v22334, maskMove37), (EN.Certificate.SharedKeys.v22373, maskMove38), (EN.Certificate.SharedKeys.v22963, maskMove39), (EN.Certificate.SharedKeys.v23029, maskMove40), (EN.Certificate.SharedKeys.v22972, maskMove13), (EN.Certificate.SharedKeys.v23038, maskMove14), (EN.Certificate.SharedKeys.v23336, maskMove15), (EN.Certificate.SharedKeys.v23387, maskMove16), (EN.Certificate.SharedKeys.v23530, maskMove54), (EN.Certificate.SharedKeys.v23557, maskMove55), (EN.Certificate.SharedKeys.v23694, maskMove56), (EN.Certificate.SharedKeys.v23742, maskMove57), (EN.Certificate.SharedKeys.v23701, maskMove25), (EN.Certificate.SharedKeys.v23749, maskMove26), (EN.Certificate.SharedKeys.v23919, maskMove27), (EN.Certificate.SharedKeys.v23943, maskMove28), (EN.Certificate.SharedKeys.v23783, maskMove45), (EN.Certificate.SharedKeys.v23817, maskMove46), (EN.Certificate.SharedKeys.v23963, maskMove47), (EN.Certificate.SharedKeys.v23996, maskMove48), (EN.Certificate.SharedKeys.v23970, maskMove29), (EN.Certificate.SharedKeys.v24003, maskMove30), (EN.Certificate.SharedKeys.v24042, maskMove31), (EN.Certificate.SharedKeys.v24087, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-94195) 33554432, #[(⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-36317) 2097152, #[(⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00613, maskMove58), (EN.Certificate.SharedKeys.v02127, maskMove59), (EN.Certificate.SharedKeys.v02833, maskMove60), (EN.Certificate.SharedKeys.v03043, maskMove61), (EN.Certificate.SharedKeys.v03381, maskMove62), (EN.Certificate.SharedKeys.v03161, maskMove63), (EN.Certificate.SharedKeys.v03542, maskMove64), (EN.Certificate.SharedKeys.v03618, maskMove65), (EN.Certificate.SharedKeys.v03720, maskMove66)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (78775) 33554432, #[(⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00625, maskMove58), (EN.Certificate.SharedKeys.v01546, maskMove67), (EN.Certificate.SharedKeys.v01796, maskMove68), (EN.Certificate.SharedKeys.v02824, maskMove69), (EN.Certificate.SharedKeys.v03374, maskMove70), (EN.Certificate.SharedKeys.v02833, maskMove60), (EN.Certificate.SharedKeys.v03381, maskMove62), (EN.Certificate.SharedKeys.v03542, maskMove64), (EN.Certificate.SharedKeys.v03720, maskMove66)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2155673) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00618, maskMove58), (EN.Certificate.SharedKeys.v01683, maskMove71), (EN.Certificate.SharedKeys.v01796, maskMove68), (EN.Certificate.SharedKeys.v03036, maskMove72), (EN.Certificate.SharedKeys.v03374, maskMove70), (EN.Certificate.SharedKeys.v03043, maskMove61), (EN.Certificate.SharedKeys.v03381, maskMove62), (EN.Certificate.SharedKeys.v03618, maskMove65), (EN.Certificate.SharedKeys.v03720, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2232589) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00615, maskMove58), (EN.Certificate.SharedKeys.v02112, maskMove73), (EN.Certificate.SharedKeys.v02824, maskMove69), (EN.Certificate.SharedKeys.v03036, maskMove72), (EN.Certificate.SharedKeys.v03374, maskMove70), (EN.Certificate.SharedKeys.v03161, maskMove63), (EN.Certificate.SharedKeys.v03542, maskMove64), (EN.Certificate.SharedKeys.v03618, maskMove65), (EN.Certificate.SharedKeys.v03720, maskMove66)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (100057) 33554432, #[(⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02127, maskMove74), (EN.Certificate.SharedKeys.v04589, maskMove0), (EN.Certificate.SharedKeys.v06444, maskMove75), (EN.Certificate.SharedKeys.v06507, maskMove76), (EN.Certificate.SharedKeys.v08955, maskMove77), (EN.Certificate.SharedKeys.v06688, maskMove78), (EN.Certificate.SharedKeys.v09202, maskMove79), (EN.Certificate.SharedKeys.v09264, maskMove80), (EN.Certificate.SharedKeys.v12167, maskMove81), (EN.Certificate.SharedKeys.v12400, maskMove82), (EN.Certificate.SharedKeys.v12661, maskMove83), (EN.Certificate.SharedKeys.v12709, maskMove84), (EN.Certificate.SharedKeys.v13430, maskMove85), (EN.Certificate.SharedKeys.v12914, maskMove86), (EN.Certificate.SharedKeys.v13707, maskMove87), (EN.Certificate.SharedKeys.v13768, maskMove88), (EN.Certificate.SharedKeys.v14273, maskMove89)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-727115) 33554432, #[(⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02126, maskMove74), (EN.Certificate.SharedKeys.v05232, maskMove90), (EN.Certificate.SharedKeys.v06444, maskMove75), (EN.Certificate.SharedKeys.v07507, maskMove91), (EN.Certificate.SharedKeys.v08955, maskMove77), (EN.Certificate.SharedKeys.v08683, maskMove92), (EN.Certificate.SharedKeys.v09202, maskMove79), (EN.Certificate.SharedKeys.v12048, maskMove93), (EN.Certificate.SharedKeys.v12167, maskMove81), (EN.Certificate.SharedKeys.v09872, maskMove94), (EN.Certificate.SharedKeys.v12661, maskMove83), (EN.Certificate.SharedKeys.v11011, maskMove95), (EN.Certificate.SharedKeys.v13430, maskMove85), (EN.Certificate.SharedKeys.v13504, maskMove96), (EN.Certificate.SharedKeys.v13707, maskMove87), (EN.Certificate.SharedKeys.v13997, maskMove97), (EN.Certificate.SharedKeys.v14273, maskMove89)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-150819) 8388608, #[(⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02125, maskMove74), (EN.Certificate.SharedKeys.v05386, maskMove98), (EN.Certificate.SharedKeys.v06507, maskMove76), (EN.Certificate.SharedKeys.v07507, maskMove91), (EN.Certificate.SharedKeys.v08955, maskMove77), (EN.Certificate.SharedKeys.v08753, maskMove99), (EN.Certificate.SharedKeys.v09264, maskMove80), (EN.Certificate.SharedKeys.v12048, maskMove93), (EN.Certificate.SharedKeys.v12167, maskMove81), (EN.Certificate.SharedKeys.v09991, maskMove100), (EN.Certificate.SharedKeys.v12709, maskMove84), (EN.Certificate.SharedKeys.v11011, maskMove95), (EN.Certificate.SharedKeys.v13430, maskMove85), (EN.Certificate.SharedKeys.v13565, maskMove101), (EN.Certificate.SharedKeys.v13768, maskMove88), (EN.Certificate.SharedKeys.v13997, maskMove97), (EN.Certificate.SharedKeys.v14273, maskMove89)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (77733) 33554432, #[(⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02124, maskMove74), (EN.Certificate.SharedKeys.v05845, maskMove102), (EN.Certificate.SharedKeys.v06688, maskMove78), (EN.Certificate.SharedKeys.v08683, maskMove92), (EN.Certificate.SharedKeys.v09202, maskMove79), (EN.Certificate.SharedKeys.v08753, maskMove99), (EN.Certificate.SharedKeys.v09264, maskMove80), (EN.Certificate.SharedKeys.v12048, maskMove93), (EN.Certificate.SharedKeys.v12167, maskMove81), (EN.Certificate.SharedKeys.v12784, maskMove103), (EN.Certificate.SharedKeys.v12914, maskMove86), (EN.Certificate.SharedKeys.v13504, maskMove96), (EN.Certificate.SharedKeys.v13707, maskMove87), (EN.Certificate.SharedKeys.v13565, maskMove101), (EN.Certificate.SharedKeys.v13768, maskMove88), (EN.Certificate.SharedKeys.v13997, maskMove97), (EN.Certificate.SharedKeys.v14273, maskMove89)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (23107) 8388608, #[(⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02123, maskMove74), (EN.Certificate.SharedKeys.v08626, maskMove104), (EN.Certificate.SharedKeys.v12400, maskMove82), (EN.Certificate.SharedKeys.v09872, maskMove94), (EN.Certificate.SharedKeys.v12661, maskMove83), (EN.Certificate.SharedKeys.v09991, maskMove100), (EN.Certificate.SharedKeys.v12709, maskMove84), (EN.Certificate.SharedKeys.v11011, maskMove95), (EN.Certificate.SharedKeys.v13430, maskMove85), (EN.Certificate.SharedKeys.v12784, maskMove103), (EN.Certificate.SharedKeys.v12914, maskMove86), (EN.Certificate.SharedKeys.v13504, maskMove96), (EN.Certificate.SharedKeys.v13707, maskMove87), (EN.Certificate.SharedKeys.v13565, maskMove101), (EN.Certificate.SharedKeys.v13768, maskMove88), (EN.Certificate.SharedKeys.v13997, maskMove97), (EN.Certificate.SharedKeys.v14273, maskMove89)]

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
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (42271) 33554432, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04589, maskMove0), (EN.Certificate.SharedKeys.v16156, maskMove105), (EN.Certificate.SharedKeys.v16584, maskMove106), (EN.Certificate.SharedKeys.v16593, maskMove2), (EN.Certificate.SharedKeys.v17829, maskMove4), (EN.Certificate.SharedKeys.v16620, maskMove34), (EN.Certificate.SharedKeys.v17870, maskMove36), (EN.Certificate.SharedKeys.v17879, maskMove6), (EN.Certificate.SharedKeys.v21597, maskMove8), (EN.Certificate.SharedKeys.v21720, maskMove51), (EN.Certificate.SharedKeys.v22288, maskMove53), (EN.Certificate.SharedKeys.v22297, maskMove10), (EN.Certificate.SharedKeys.v22859, maskMove12), (EN.Certificate.SharedKeys.v22371, maskMove38), (EN.Certificate.SharedKeys.v23028, maskMove40), (EN.Certificate.SharedKeys.v23039, maskMove14), (EN.Certificate.SharedKeys.v23388, maskMove16), (EN.Certificate.SharedKeys.v21720, maskMove107), (EN.Certificate.SharedKeys.v22288, maskMove108), (EN.Certificate.SharedKeys.v22297, maskMove18), (EN.Certificate.SharedKeys.v22859, maskMove20), (EN.Certificate.SharedKeys.v22371, maskMove42), (EN.Certificate.SharedKeys.v23028, maskMove44), (EN.Certificate.SharedKeys.v23039, maskMove22), (EN.Certificate.SharedKeys.v23388, maskMove24), (EN.Certificate.SharedKeys.v23558, maskMove55), (EN.Certificate.SharedKeys.v23743, maskMove57), (EN.Certificate.SharedKeys.v23751, maskMove26), (EN.Certificate.SharedKeys.v23944, maskMove28), (EN.Certificate.SharedKeys.v23815, maskMove46), (EN.Certificate.SharedKeys.v23995, maskMove48), (EN.Certificate.SharedKeys.v24004, maskMove30), (EN.Certificate.SharedKeys.v24088, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (658801) 33554432, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04588, maskMove0), (EN.Certificate.SharedKeys.v16441, maskMove109), (EN.Certificate.SharedKeys.v16584, maskMove106), (EN.Certificate.SharedKeys.v17755, maskMove3), (EN.Certificate.SharedKeys.v17829, maskMove4), (EN.Certificate.SharedKeys.v17789, maskMove35), (EN.Certificate.SharedKeys.v17870, maskMove36), (EN.Certificate.SharedKeys.v21576, maskMove7), (EN.Certificate.SharedKeys.v21597, maskMove8), (EN.Certificate.SharedKeys.v22233, maskMove52), (EN.Certificate.SharedKeys.v22288, maskMove53), (EN.Certificate.SharedKeys.v22817, maskMove11), (EN.Certificate.SharedKeys.v22859, maskMove12), (EN.Certificate.SharedKeys.v22962, maskMove39), (EN.Certificate.SharedKeys.v23028, maskMove40), (EN.Certificate.SharedKeys.v23337, maskMove15), (EN.Certificate.SharedKeys.v23388, maskMove16), (EN.Certificate.SharedKeys.v22233, maskMove110), (EN.Certificate.SharedKeys.v22288, maskMove108), (EN.Certificate.SharedKeys.v22817, maskMove19), (EN.Certificate.SharedKeys.v22859, maskMove20), (EN.Certificate.SharedKeys.v22962, maskMove43), (EN.Certificate.SharedKeys.v23028, maskMove44), (EN.Certificate.SharedKeys.v23337, maskMove23), (EN.Certificate.SharedKeys.v23388, maskMove24), (EN.Certificate.SharedKeys.v23695, maskMove56), (EN.Certificate.SharedKeys.v23743, maskMove57), (EN.Certificate.SharedKeys.v23920, maskMove27), (EN.Certificate.SharedKeys.v23944, maskMove28), (EN.Certificate.SharedKeys.v23962, maskMove47), (EN.Certificate.SharedKeys.v23995, maskMove48), (EN.Certificate.SharedKeys.v24043, maskMove31), (EN.Certificate.SharedKeys.v24088, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-815565) 67108864, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04587, maskMove0), (EN.Certificate.SharedKeys.v16449, maskMove1), (EN.Certificate.SharedKeys.v16593, maskMove2), (EN.Certificate.SharedKeys.v17755, maskMove3), (EN.Certificate.SharedKeys.v17829, maskMove4), (EN.Certificate.SharedKeys.v17799, maskMove5), (EN.Certificate.SharedKeys.v17879, maskMove6), (EN.Certificate.SharedKeys.v21576, maskMove7), (EN.Certificate.SharedKeys.v21597, maskMove8), (EN.Certificate.SharedKeys.v22242, maskMove9), (EN.Certificate.SharedKeys.v22297, maskMove10), (EN.Certificate.SharedKeys.v22817, maskMove11), (EN.Certificate.SharedKeys.v22859, maskMove12), (EN.Certificate.SharedKeys.v22973, maskMove13), (EN.Certificate.SharedKeys.v23039, maskMove14), (EN.Certificate.SharedKeys.v23337, maskMove15), (EN.Certificate.SharedKeys.v23388, maskMove16), (EN.Certificate.SharedKeys.v22242, maskMove17), (EN.Certificate.SharedKeys.v22297, maskMove18), (EN.Certificate.SharedKeys.v22817, maskMove19), (EN.Certificate.SharedKeys.v22859, maskMove20), (EN.Certificate.SharedKeys.v22973, maskMove21), (EN.Certificate.SharedKeys.v23039, maskMove22), (EN.Certificate.SharedKeys.v23337, maskMove23), (EN.Certificate.SharedKeys.v23388, maskMove24), (EN.Certificate.SharedKeys.v23703, maskMove25), (EN.Certificate.SharedKeys.v23751, maskMove26), (EN.Certificate.SharedKeys.v23920, maskMove27), (EN.Certificate.SharedKeys.v23944, maskMove28), (EN.Certificate.SharedKeys.v23971, maskMove29), (EN.Certificate.SharedKeys.v24004, maskMove30), (EN.Certificate.SharedKeys.v24043, maskMove31), (EN.Certificate.SharedKeys.v24088, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03552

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
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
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
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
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
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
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
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2044001) 67108864, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04586, maskMove0), (EN.Certificate.SharedKeys.v16469, maskMove1), (EN.Certificate.SharedKeys.v16620, maskMove2), (EN.Certificate.SharedKeys.v17789, maskMove3), (EN.Certificate.SharedKeys.v17870, maskMove4), (EN.Certificate.SharedKeys.v17799, maskMove5), (EN.Certificate.SharedKeys.v17879, maskMove6), (EN.Certificate.SharedKeys.v21576, maskMove7), (EN.Certificate.SharedKeys.v21597, maskMove8), (EN.Certificate.SharedKeys.v22332, maskMove9), (EN.Certificate.SharedKeys.v22371, maskMove10), (EN.Certificate.SharedKeys.v22962, maskMove11), (EN.Certificate.SharedKeys.v23028, maskMove12), (EN.Certificate.SharedKeys.v22973, maskMove13), (EN.Certificate.SharedKeys.v23039, maskMove14), (EN.Certificate.SharedKeys.v23337, maskMove15), (EN.Certificate.SharedKeys.v23388, maskMove16), (EN.Certificate.SharedKeys.v22332, maskMove17), (EN.Certificate.SharedKeys.v22371, maskMove18), (EN.Certificate.SharedKeys.v22962, maskMove19), (EN.Certificate.SharedKeys.v23028, maskMove20), (EN.Certificate.SharedKeys.v22973, maskMove21), (EN.Certificate.SharedKeys.v23039, maskMove22), (EN.Certificate.SharedKeys.v23337, maskMove23), (EN.Certificate.SharedKeys.v23388, maskMove24), (EN.Certificate.SharedKeys.v23781, maskMove25), (EN.Certificate.SharedKeys.v23815, maskMove26), (EN.Certificate.SharedKeys.v23962, maskMove27), (EN.Certificate.SharedKeys.v23995, maskMove28), (EN.Certificate.SharedKeys.v23971, maskMove29), (EN.Certificate.SharedKeys.v24004, maskMove30), (EN.Certificate.SharedKeys.v24043, maskMove31), (EN.Certificate.SharedKeys.v24088, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (111081) 16777216, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04585, maskMove33), (EN.Certificate.SharedKeys.v21654, maskMove34), (EN.Certificate.SharedKeys.v21720, maskMove35), (EN.Certificate.SharedKeys.v22233, maskMove36), (EN.Certificate.SharedKeys.v22288, maskMove37), (EN.Certificate.SharedKeys.v22242, maskMove38), (EN.Certificate.SharedKeys.v22297, maskMove39), (EN.Certificate.SharedKeys.v22817, maskMove40), (EN.Certificate.SharedKeys.v22859, maskMove41), (EN.Certificate.SharedKeys.v22332, maskMove9), (EN.Certificate.SharedKeys.v22371, maskMove10), (EN.Certificate.SharedKeys.v22962, maskMove11), (EN.Certificate.SharedKeys.v23028, maskMove12), (EN.Certificate.SharedKeys.v22973, maskMove13), (EN.Certificate.SharedKeys.v23039, maskMove14), (EN.Certificate.SharedKeys.v23337, maskMove15), (EN.Certificate.SharedKeys.v23388, maskMove16), (EN.Certificate.SharedKeys.v23531, maskMove42), (EN.Certificate.SharedKeys.v23558, maskMove43), (EN.Certificate.SharedKeys.v23695, maskMove44), (EN.Certificate.SharedKeys.v23743, maskMove45), (EN.Certificate.SharedKeys.v23703, maskMove46), (EN.Certificate.SharedKeys.v23751, maskMove47), (EN.Certificate.SharedKeys.v23920, maskMove48), (EN.Certificate.SharedKeys.v23944, maskMove49), (EN.Certificate.SharedKeys.v23781, maskMove25), (EN.Certificate.SharedKeys.v23815, maskMove26), (EN.Certificate.SharedKeys.v23962, maskMove27), (EN.Certificate.SharedKeys.v23995, maskMove28), (EN.Certificate.SharedKeys.v23971, maskMove29), (EN.Certificate.SharedKeys.v24004, maskMove30), (EN.Certificate.SharedKeys.v24043, maskMove31), (EN.Certificate.SharedKeys.v24088, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (111081) 16777216, #[(⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (498071) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00661, maskMove50), (EN.Certificate.SharedKeys.v02148, maskMove51), (EN.Certificate.SharedKeys.v02972, maskMove52), (EN.Certificate.SharedKeys.v02917, maskMove53), (EN.Certificate.SharedKeys.v03431, maskMove54), (EN.Certificate.SharedKeys.v03174, maskMove55), (EN.Certificate.SharedKeys.v03591, maskMove56), (EN.Certificate.SharedKeys.v03596, maskMove57), (EN.Certificate.SharedKeys.v03748, maskMove58)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (447951) 16777216, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00666, maskMove50), (EN.Certificate.SharedKeys.v01608, maskMove59), (EN.Certificate.SharedKeys.v01824, maskMove60), (EN.Certificate.SharedKeys.v02963, maskMove61), (EN.Certificate.SharedKeys.v03424, maskMove62), (EN.Certificate.SharedKeys.v02917, maskMove53), (EN.Certificate.SharedKeys.v03431, maskMove54), (EN.Certificate.SharedKeys.v03596, maskMove57), (EN.Certificate.SharedKeys.v03748, maskMove58)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (2347303) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00669, maskMove63), (EN.Certificate.SharedKeys.v01604, maskMove64), (EN.Certificate.SharedKeys.v01824, maskMove60), (EN.Certificate.SharedKeys.v02908, maskMove65), (EN.Certificate.SharedKeys.v03424, maskMove62), (EN.Certificate.SharedKeys.v02972, maskMove52), (EN.Certificate.SharedKeys.v03431, maskMove54), (EN.Certificate.SharedKeys.v03591, maskMove56), (EN.Certificate.SharedKeys.v03748, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1071279) 33554432, #[(⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00663, maskMove50), (EN.Certificate.SharedKeys.v02133, maskMove66), (EN.Certificate.SharedKeys.v02908, maskMove65), (EN.Certificate.SharedKeys.v02963, maskMove61), (EN.Certificate.SharedKeys.v03424, maskMove62), (EN.Certificate.SharedKeys.v03174, maskMove55), (EN.Certificate.SharedKeys.v03591, maskMove56), (EN.Certificate.SharedKeys.v03596, maskMove57), (EN.Certificate.SharedKeys.v03748, maskMove58)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (853431) 67108864, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02148, maskMove67), (EN.Certificate.SharedKeys.v04595, maskMove0), (EN.Certificate.SharedKeys.v06458, maskMove68), (EN.Certificate.SharedKeys.v06493, maskMove69), (EN.Certificate.SharedKeys.v08969, maskMove70), (EN.Certificate.SharedKeys.v06695, maskMove71), (EN.Certificate.SharedKeys.v09216, maskMove72), (EN.Certificate.SharedKeys.v09243, maskMove73), (EN.Certificate.SharedKeys.v12180, maskMove74), (EN.Certificate.SharedKeys.v12406, maskMove75), (EN.Certificate.SharedKeys.v12668, maskMove76), (EN.Certificate.SharedKeys.v12702, maskMove77), (EN.Certificate.SharedKeys.v13440, maskMove78), (EN.Certificate.SharedKeys.v12921, maskMove79), (EN.Certificate.SharedKeys.v13721, maskMove80), (EN.Certificate.SharedKeys.v13754, maskMove81), (EN.Certificate.SharedKeys.v14280, maskMove82)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2658535) 33554432, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02147, maskMove67), (EN.Certificate.SharedKeys.v05260, maskMove83), (EN.Certificate.SharedKeys.v06458, maskMove68), (EN.Certificate.SharedKeys.v07519, maskMove84), (EN.Certificate.SharedKeys.v08969, maskMove70), (EN.Certificate.SharedKeys.v08704, maskMove85), (EN.Certificate.SharedKeys.v09216, maskMove72), (EN.Certificate.SharedKeys.v12055, maskMove86), (EN.Certificate.SharedKeys.v12180, maskMove74), (EN.Certificate.SharedKeys.v09886, maskMove87), (EN.Certificate.SharedKeys.v12668, maskMove76), (EN.Certificate.SharedKeys.v11029, maskMove88), (EN.Certificate.SharedKeys.v13440, maskMove78), (EN.Certificate.SharedKeys.v13518, maskMove89), (EN.Certificate.SharedKeys.v13721, maskMove80), (EN.Certificate.SharedKeys.v14004, maskMove90), (EN.Certificate.SharedKeys.v14280, maskMove82)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-95793) 33554432, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02146, maskMove67), (EN.Certificate.SharedKeys.v05323, maskMove91), (EN.Certificate.SharedKeys.v06493, maskMove69), (EN.Certificate.SharedKeys.v07519, maskMove84), (EN.Certificate.SharedKeys.v08969, maskMove70), (EN.Certificate.SharedKeys.v08732, maskMove92), (EN.Certificate.SharedKeys.v09243, maskMove73), (EN.Certificate.SharedKeys.v12055, maskMove86), (EN.Certificate.SharedKeys.v12180, maskMove74), (EN.Certificate.SharedKeys.v09956, maskMove93), (EN.Certificate.SharedKeys.v12702, maskMove77), (EN.Certificate.SharedKeys.v11029, maskMove88), (EN.Certificate.SharedKeys.v13440, maskMove78), (EN.Certificate.SharedKeys.v13551, maskMove94), (EN.Certificate.SharedKeys.v13754, maskMove81), (EN.Certificate.SharedKeys.v14004, maskMove90), (EN.Certificate.SharedKeys.v14280, maskMove82)]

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
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1253479) 16777216, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02145, maskMove67), (EN.Certificate.SharedKeys.v05849, maskMove95), (EN.Certificate.SharedKeys.v06695, maskMove71), (EN.Certificate.SharedKeys.v08704, maskMove85), (EN.Certificate.SharedKeys.v09216, maskMove72), (EN.Certificate.SharedKeys.v08732, maskMove92), (EN.Certificate.SharedKeys.v09243, maskMove73), (EN.Certificate.SharedKeys.v12055, maskMove86), (EN.Certificate.SharedKeys.v12180, maskMove74), (EN.Certificate.SharedKeys.v12788, maskMove96), (EN.Certificate.SharedKeys.v12921, maskMove79), (EN.Certificate.SharedKeys.v13518, maskMove89), (EN.Certificate.SharedKeys.v13721, maskMove80), (EN.Certificate.SharedKeys.v13551, maskMove94), (EN.Certificate.SharedKeys.v13754, maskMove81), (EN.Certificate.SharedKeys.v14004, maskMove90), (EN.Certificate.SharedKeys.v14280, maskMove82)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4924977) 67108864, #[(⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02144, maskMove67), (EN.Certificate.SharedKeys.v08639, maskMove97), (EN.Certificate.SharedKeys.v12406, maskMove75), (EN.Certificate.SharedKeys.v09886, maskMove87), (EN.Certificate.SharedKeys.v12668, maskMove76), (EN.Certificate.SharedKeys.v09956, maskMove93), (EN.Certificate.SharedKeys.v12702, maskMove77), (EN.Certificate.SharedKeys.v11029, maskMove88), (EN.Certificate.SharedKeys.v13440, maskMove78), (EN.Certificate.SharedKeys.v12788, maskMove96), (EN.Certificate.SharedKeys.v12921, maskMove79), (EN.Certificate.SharedKeys.v13518, maskMove89), (EN.Certificate.SharedKeys.v13721, maskMove80), (EN.Certificate.SharedKeys.v13551, maskMove94), (EN.Certificate.SharedKeys.v13754, maskMove81), (EN.Certificate.SharedKeys.v14004, maskMove90), (EN.Certificate.SharedKeys.v14280, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1165771) 33554432, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04595, maskMove0), (EN.Certificate.SharedKeys.v16157, maskMove98), (EN.Certificate.SharedKeys.v16586, maskMove99), (EN.Certificate.SharedKeys.v16591, maskMove100), (EN.Certificate.SharedKeys.v17831, maskMove101), (EN.Certificate.SharedKeys.v16621, maskMove2), (EN.Certificate.SharedKeys.v17872, maskMove4), (EN.Certificate.SharedKeys.v17876, maskMove6), (EN.Certificate.SharedKeys.v21599, maskMove8), (EN.Certificate.SharedKeys.v21721, maskMove35), (EN.Certificate.SharedKeys.v22289, maskMove37), (EN.Certificate.SharedKeys.v22296, maskMove39), (EN.Certificate.SharedKeys.v22860, maskMove41), (EN.Certificate.SharedKeys.v22372, maskMove10), (EN.Certificate.SharedKeys.v23030, maskMove12), (EN.Certificate.SharedKeys.v23037, maskMove14), (EN.Certificate.SharedKeys.v23389, maskMove16), (EN.Certificate.SharedKeys.v21721, maskMove102), (EN.Certificate.SharedKeys.v22289, maskMove103), (EN.Certificate.SharedKeys.v22296, maskMove104), (EN.Certificate.SharedKeys.v22860, maskMove105), (EN.Certificate.SharedKeys.v22372, maskMove18), (EN.Certificate.SharedKeys.v23030, maskMove20), (EN.Certificate.SharedKeys.v23037, maskMove22), (EN.Certificate.SharedKeys.v23389, maskMove24), (EN.Certificate.SharedKeys.v23559, maskMove43), (EN.Certificate.SharedKeys.v23744, maskMove45), (EN.Certificate.SharedKeys.v23750, maskMove47), (EN.Certificate.SharedKeys.v23945, maskMove49), (EN.Certificate.SharedKeys.v23816, maskMove26), (EN.Certificate.SharedKeys.v23997, maskMove28), (EN.Certificate.SharedKeys.v24002, maskMove30), (EN.Certificate.SharedKeys.v24089, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (673177) 16777216, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04594, maskMove0), (EN.Certificate.SharedKeys.v16443, maskMove106), (EN.Certificate.SharedKeys.v16586, maskMove99), (EN.Certificate.SharedKeys.v17756, maskMove107), (EN.Certificate.SharedKeys.v17831, maskMove101), (EN.Certificate.SharedKeys.v17792, maskMove3), (EN.Certificate.SharedKeys.v17872, maskMove4), (EN.Certificate.SharedKeys.v21577, maskMove7), (EN.Certificate.SharedKeys.v21599, maskMove8), (EN.Certificate.SharedKeys.v22234, maskMove36), (EN.Certificate.SharedKeys.v22289, maskMove37), (EN.Certificate.SharedKeys.v22818, maskMove40), (EN.Certificate.SharedKeys.v22860, maskMove41), (EN.Certificate.SharedKeys.v22964, maskMove11), (EN.Certificate.SharedKeys.v23030, maskMove12), (EN.Certificate.SharedKeys.v23338, maskMove15), (EN.Certificate.SharedKeys.v23389, maskMove16), (EN.Certificate.SharedKeys.v22234, maskMove108), (EN.Certificate.SharedKeys.v22289, maskMove103), (EN.Certificate.SharedKeys.v22818, maskMove109), (EN.Certificate.SharedKeys.v22860, maskMove105), (EN.Certificate.SharedKeys.v22964, maskMove19), (EN.Certificate.SharedKeys.v23030, maskMove20), (EN.Certificate.SharedKeys.v23338, maskMove23), (EN.Certificate.SharedKeys.v23389, maskMove24), (EN.Certificate.SharedKeys.v23696, maskMove44), (EN.Certificate.SharedKeys.v23744, maskMove45), (EN.Certificate.SharedKeys.v23921, maskMove48), (EN.Certificate.SharedKeys.v23945, maskMove49), (EN.Certificate.SharedKeys.v23964, maskMove27), (EN.Certificate.SharedKeys.v23997, maskMove28), (EN.Certificate.SharedKeys.v24044, maskMove31), (EN.Certificate.SharedKeys.v24089, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (131517) 33554432, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04593, maskMove0), (EN.Certificate.SharedKeys.v16447, maskMove110), (EN.Certificate.SharedKeys.v16591, maskMove100), (EN.Certificate.SharedKeys.v17756, maskMove107), (EN.Certificate.SharedKeys.v17831, maskMove101), (EN.Certificate.SharedKeys.v17796, maskMove5), (EN.Certificate.SharedKeys.v17876, maskMove6), (EN.Certificate.SharedKeys.v21577, maskMove7), (EN.Certificate.SharedKeys.v21599, maskMove8), (EN.Certificate.SharedKeys.v22241, maskMove38), (EN.Certificate.SharedKeys.v22296, maskMove39), (EN.Certificate.SharedKeys.v22818, maskMove40), (EN.Certificate.SharedKeys.v22860, maskMove41), (EN.Certificate.SharedKeys.v22971, maskMove13), (EN.Certificate.SharedKeys.v23037, maskMove14), (EN.Certificate.SharedKeys.v23338, maskMove15), (EN.Certificate.SharedKeys.v23389, maskMove16), (EN.Certificate.SharedKeys.v22241, maskMove111), (EN.Certificate.SharedKeys.v22296, maskMove104), (EN.Certificate.SharedKeys.v22818, maskMove109), (EN.Certificate.SharedKeys.v22860, maskMove105), (EN.Certificate.SharedKeys.v22971, maskMove21), (EN.Certificate.SharedKeys.v23037, maskMove22), (EN.Certificate.SharedKeys.v23338, maskMove23), (EN.Certificate.SharedKeys.v23389, maskMove24), (EN.Certificate.SharedKeys.v23702, maskMove46), (EN.Certificate.SharedKeys.v23750, maskMove47), (EN.Certificate.SharedKeys.v23921, maskMove48), (EN.Certificate.SharedKeys.v23945, maskMove49), (EN.Certificate.SharedKeys.v23969, maskMove29), (EN.Certificate.SharedKeys.v24002, maskMove30), (EN.Certificate.SharedKeys.v24044, maskMove31), (EN.Certificate.SharedKeys.v24089, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1259621) 33554432, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04592, maskMove0), (EN.Certificate.SharedKeys.v16470, maskMove1), (EN.Certificate.SharedKeys.v16621, maskMove2), (EN.Certificate.SharedKeys.v17792, maskMove3), (EN.Certificate.SharedKeys.v17872, maskMove4), (EN.Certificate.SharedKeys.v17796, maskMove5), (EN.Certificate.SharedKeys.v17876, maskMove6), (EN.Certificate.SharedKeys.v21577, maskMove7), (EN.Certificate.SharedKeys.v21599, maskMove8), (EN.Certificate.SharedKeys.v22333, maskMove9), (EN.Certificate.SharedKeys.v22372, maskMove10), (EN.Certificate.SharedKeys.v22964, maskMove11), (EN.Certificate.SharedKeys.v23030, maskMove12), (EN.Certificate.SharedKeys.v22971, maskMove13), (EN.Certificate.SharedKeys.v23037, maskMove14), (EN.Certificate.SharedKeys.v23338, maskMove15), (EN.Certificate.SharedKeys.v23389, maskMove16), (EN.Certificate.SharedKeys.v22333, maskMove17), (EN.Certificate.SharedKeys.v22372, maskMove18), (EN.Certificate.SharedKeys.v22964, maskMove19), (EN.Certificate.SharedKeys.v23030, maskMove20), (EN.Certificate.SharedKeys.v22971, maskMove21), (EN.Certificate.SharedKeys.v23037, maskMove22), (EN.Certificate.SharedKeys.v23338, maskMove23), (EN.Certificate.SharedKeys.v23389, maskMove24), (EN.Certificate.SharedKeys.v23782, maskMove25), (EN.Certificate.SharedKeys.v23816, maskMove26), (EN.Certificate.SharedKeys.v23964, maskMove27), (EN.Certificate.SharedKeys.v23997, maskMove28), (EN.Certificate.SharedKeys.v23969, maskMove29), (EN.Certificate.SharedKeys.v24002, maskMove30), (EN.Certificate.SharedKeys.v24044, maskMove31), (EN.Certificate.SharedKeys.v24089, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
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
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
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
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050843
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-306485) 67108864, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04591, maskMove0), (EN.Certificate.SharedKeys.v21655, maskMove1), (EN.Certificate.SharedKeys.v21721, maskMove2), (EN.Certificate.SharedKeys.v22234, maskMove3), (EN.Certificate.SharedKeys.v22289, maskMove4), (EN.Certificate.SharedKeys.v22241, maskMove5), (EN.Certificate.SharedKeys.v22296, maskMove6), (EN.Certificate.SharedKeys.v22818, maskMove7), (EN.Certificate.SharedKeys.v22860, maskMove8), (EN.Certificate.SharedKeys.v22333, maskMove9), (EN.Certificate.SharedKeys.v22372, maskMove10), (EN.Certificate.SharedKeys.v22964, maskMove11), (EN.Certificate.SharedKeys.v23030, maskMove12), (EN.Certificate.SharedKeys.v22971, maskMove13), (EN.Certificate.SharedKeys.v23037, maskMove14), (EN.Certificate.SharedKeys.v23338, maskMove15), (EN.Certificate.SharedKeys.v23389, maskMove16), (EN.Certificate.SharedKeys.v23532, maskMove17), (EN.Certificate.SharedKeys.v23559, maskMove18), (EN.Certificate.SharedKeys.v23696, maskMove19), (EN.Certificate.SharedKeys.v23744, maskMove20), (EN.Certificate.SharedKeys.v23702, maskMove21), (EN.Certificate.SharedKeys.v23750, maskMove22), (EN.Certificate.SharedKeys.v23921, maskMove23), (EN.Certificate.SharedKeys.v23945, maskMove24), (EN.Certificate.SharedKeys.v23782, maskMove25), (EN.Certificate.SharedKeys.v23816, maskMove26), (EN.Certificate.SharedKeys.v23964, maskMove27), (EN.Certificate.SharedKeys.v23997, maskMove28), (EN.Certificate.SharedKeys.v23969, maskMove29), (EN.Certificate.SharedKeys.v24002, maskMove30), (EN.Certificate.SharedKeys.v24044, maskMove31), (EN.Certificate.SharedKeys.v24089, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-306485) 67108864, #[(⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (218907) 33554432, #[(⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02164, maskMove33), (EN.Certificate.SharedKeys.v04601, maskMove34), (EN.Certificate.SharedKeys.v06556, maskMove35), (EN.Certificate.SharedKeys.v06556, maskMove36), (EN.Certificate.SharedKeys.v09007, maskMove37), (EN.Certificate.SharedKeys.v06746, maskMove38), (EN.Certificate.SharedKeys.v09277, maskMove39), (EN.Certificate.SharedKeys.v09277, maskMove40), (EN.Certificate.SharedKeys.v12185, maskMove41), (EN.Certificate.SharedKeys.v12340, maskMove42), (EN.Certificate.SharedKeys.v12716, maskMove43), (EN.Certificate.SharedKeys.v12716, maskMove44), (EN.Certificate.SharedKeys.v13448, maskMove45), (EN.Certificate.SharedKeys.v12934, maskMove46), (EN.Certificate.SharedKeys.v13775, maskMove47), (EN.Certificate.SharedKeys.v13775, maskMove48), (EN.Certificate.SharedKeys.v14286, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (473505) 33554432, #[(⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02163, maskMove50), (EN.Certificate.SharedKeys.v05393, maskMove51), (EN.Certificate.SharedKeys.v06556, maskMove35), (EN.Certificate.SharedKeys.v07562, maskMove52), (EN.Certificate.SharedKeys.v09007, maskMove37), (EN.Certificate.SharedKeys.v08767, maskMove53), (EN.Certificate.SharedKeys.v09277, maskMove39), (EN.Certificate.SharedKeys.v12066, maskMove54), (EN.Certificate.SharedKeys.v12185, maskMove41), (EN.Certificate.SharedKeys.v10033, maskMove55), (EN.Certificate.SharedKeys.v12716, maskMove43), (EN.Certificate.SharedKeys.v11068, maskMove56), (EN.Certificate.SharedKeys.v13448, maskMove45), (EN.Certificate.SharedKeys.v13572, maskMove57), (EN.Certificate.SharedKeys.v13775, maskMove47), (EN.Certificate.SharedKeys.v14010, maskMove58), (EN.Certificate.SharedKeys.v14286, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (473505) 33554432, #[(⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2558737) 67108864, #[(⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02162, maskMove33), (EN.Certificate.SharedKeys.v05869, maskMove59), (EN.Certificate.SharedKeys.v06746, maskMove38), (EN.Certificate.SharedKeys.v08767, maskMove53), (EN.Certificate.SharedKeys.v09277, maskMove39), (EN.Certificate.SharedKeys.v08767, maskMove60), (EN.Certificate.SharedKeys.v09277, maskMove40), (EN.Certificate.SharedKeys.v12066, maskMove54), (EN.Certificate.SharedKeys.v12185, maskMove41), (EN.Certificate.SharedKeys.v12801, maskMove61), (EN.Certificate.SharedKeys.v12934, maskMove46), (EN.Certificate.SharedKeys.v13572, maskMove57), (EN.Certificate.SharedKeys.v13775, maskMove47), (EN.Certificate.SharedKeys.v13572, maskMove62), (EN.Certificate.SharedKeys.v13775, maskMove48), (EN.Certificate.SharedKeys.v14010, maskMove58), (EN.Certificate.SharedKeys.v14286, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (101215) 67108864, #[(⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02161, maskMove33), (EN.Certificate.SharedKeys.v08541, maskMove63), (EN.Certificate.SharedKeys.v12340, maskMove42), (EN.Certificate.SharedKeys.v10033, maskMove55), (EN.Certificate.SharedKeys.v12716, maskMove43), (EN.Certificate.SharedKeys.v10033, maskMove64), (EN.Certificate.SharedKeys.v12716, maskMove44), (EN.Certificate.SharedKeys.v11068, maskMove56), (EN.Certificate.SharedKeys.v13448, maskMove45), (EN.Certificate.SharedKeys.v12801, maskMove61), (EN.Certificate.SharedKeys.v12934, maskMove46), (EN.Certificate.SharedKeys.v13572, maskMove57), (EN.Certificate.SharedKeys.v13775, maskMove47), (EN.Certificate.SharedKeys.v13572, maskMove62), (EN.Certificate.SharedKeys.v13775, maskMove48), (EN.Certificate.SharedKeys.v14010, maskMove58), (EN.Certificate.SharedKeys.v14286, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (244573) 67108864, #[(⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04601, maskMove34), (EN.Certificate.SharedKeys.v16158, maskMove65), (EN.Certificate.SharedKeys.v16600, maskMove66), (EN.Certificate.SharedKeys.v16600, maskMove67), (EN.Certificate.SharedKeys.v17837, maskMove68), (EN.Certificate.SharedKeys.v16629, maskMove69), (EN.Certificate.SharedKeys.v17881, maskMove70), (EN.Certificate.SharedKeys.v17881, maskMove71), (EN.Certificate.SharedKeys.v21600, maskMove72), (EN.Certificate.SharedKeys.v21708, maskMove2), (EN.Certificate.SharedKeys.v22298, maskMove4), (EN.Certificate.SharedKeys.v22298, maskMove6), (EN.Certificate.SharedKeys.v22861, maskMove8), (EN.Certificate.SharedKeys.v22374, maskMove10), (EN.Certificate.SharedKeys.v23040, maskMove12), (EN.Certificate.SharedKeys.v23040, maskMove14), (EN.Certificate.SharedKeys.v23390, maskMove16), (EN.Certificate.SharedKeys.v21722, maskMove73), (EN.Certificate.SharedKeys.v22305, maskMove74), (EN.Certificate.SharedKeys.v22305, maskMove75), (EN.Certificate.SharedKeys.v22867, maskMove76), (EN.Certificate.SharedKeys.v22380, maskMove77), (EN.Certificate.SharedKeys.v23048, maskMove78), (EN.Certificate.SharedKeys.v23048, maskMove79), (EN.Certificate.SharedKeys.v23397, maskMove80), (EN.Certificate.SharedKeys.v23560, maskMove18), (EN.Certificate.SharedKeys.v23752, maskMove20), (EN.Certificate.SharedKeys.v23752, maskMove22), (EN.Certificate.SharedKeys.v23946, maskMove24), (EN.Certificate.SharedKeys.v23818, maskMove26), (EN.Certificate.SharedKeys.v24005, maskMove28), (EN.Certificate.SharedKeys.v24005, maskMove30), (EN.Certificate.SharedKeys.v24090, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-51659) 16777216, #[(⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04600, maskMove81), (EN.Certificate.SharedKeys.v16450, maskMove82), (EN.Certificate.SharedKeys.v16600, maskMove66), (EN.Certificate.SharedKeys.v17757, maskMove83), (EN.Certificate.SharedKeys.v17837, maskMove68), (EN.Certificate.SharedKeys.v17801, maskMove84), (EN.Certificate.SharedKeys.v17881, maskMove70), (EN.Certificate.SharedKeys.v21579, maskMove85), (EN.Certificate.SharedKeys.v21600, maskMove72), (EN.Certificate.SharedKeys.v22243, maskMove3), (EN.Certificate.SharedKeys.v22298, maskMove4), (EN.Certificate.SharedKeys.v22819, maskMove7), (EN.Certificate.SharedKeys.v22861, maskMove8), (EN.Certificate.SharedKeys.v22974, maskMove11), (EN.Certificate.SharedKeys.v23040, maskMove12), (EN.Certificate.SharedKeys.v23339, maskMove15), (EN.Certificate.SharedKeys.v23390, maskMove16), (EN.Certificate.SharedKeys.v22250, maskMove86), (EN.Certificate.SharedKeys.v22305, maskMove74), (EN.Certificate.SharedKeys.v22825, maskMove87), (EN.Certificate.SharedKeys.v22867, maskMove76), (EN.Certificate.SharedKeys.v22982, maskMove88), (EN.Certificate.SharedKeys.v23048, maskMove78), (EN.Certificate.SharedKeys.v23346, maskMove89), (EN.Certificate.SharedKeys.v23397, maskMove80), (EN.Certificate.SharedKeys.v23704, maskMove19), (EN.Certificate.SharedKeys.v23752, maskMove20), (EN.Certificate.SharedKeys.v23922, maskMove23), (EN.Certificate.SharedKeys.v23946, maskMove24), (EN.Certificate.SharedKeys.v23972, maskMove27), (EN.Certificate.SharedKeys.v24005, maskMove28), (EN.Certificate.SharedKeys.v24045, maskMove31), (EN.Certificate.SharedKeys.v24090, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-51659) 16777216, #[(⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2010789) 33554432, #[(⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04599, maskMove34), (EN.Certificate.SharedKeys.v16473, maskMove90), (EN.Certificate.SharedKeys.v16629, maskMove69), (EN.Certificate.SharedKeys.v17801, maskMove84), (EN.Certificate.SharedKeys.v17881, maskMove70), (EN.Certificate.SharedKeys.v17801, maskMove91), (EN.Certificate.SharedKeys.v17881, maskMove71), (EN.Certificate.SharedKeys.v21579, maskMove85), (EN.Certificate.SharedKeys.v21600, maskMove72), (EN.Certificate.SharedKeys.v22335, maskMove9), (EN.Certificate.SharedKeys.v22374, maskMove10), (EN.Certificate.SharedKeys.v22974, maskMove11), (EN.Certificate.SharedKeys.v23040, maskMove12), (EN.Certificate.SharedKeys.v22974, maskMove13), (EN.Certificate.SharedKeys.v23040, maskMove14), (EN.Certificate.SharedKeys.v23339, maskMove15), (EN.Certificate.SharedKeys.v23390, maskMove16), (EN.Certificate.SharedKeys.v22341, maskMove92), (EN.Certificate.SharedKeys.v22380, maskMove77), (EN.Certificate.SharedKeys.v22982, maskMove88), (EN.Certificate.SharedKeys.v23048, maskMove78), (EN.Certificate.SharedKeys.v22982, maskMove93), (EN.Certificate.SharedKeys.v23048, maskMove79), (EN.Certificate.SharedKeys.v23346, maskMove89), (EN.Certificate.SharedKeys.v23397, maskMove80), (EN.Certificate.SharedKeys.v23784, maskMove25), (EN.Certificate.SharedKeys.v23818, maskMove26), (EN.Certificate.SharedKeys.v23972, maskMove27), (EN.Certificate.SharedKeys.v24005, maskMove28), (EN.Certificate.SharedKeys.v23972, maskMove29), (EN.Certificate.SharedKeys.v24005, maskMove30), (EN.Certificate.SharedKeys.v24045, maskMove31), (EN.Certificate.SharedKeys.v24090, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-49123) 4194304, #[(⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04598, maskMove34), (EN.Certificate.SharedKeys.v21643, maskMove1), (EN.Certificate.SharedKeys.v21708, maskMove2), (EN.Certificate.SharedKeys.v22243, maskMove3), (EN.Certificate.SharedKeys.v22298, maskMove4), (EN.Certificate.SharedKeys.v22243, maskMove5), (EN.Certificate.SharedKeys.v22298, maskMove6), (EN.Certificate.SharedKeys.v22819, maskMove7), (EN.Certificate.SharedKeys.v22861, maskMove8), (EN.Certificate.SharedKeys.v22335, maskMove9), (EN.Certificate.SharedKeys.v22374, maskMove10), (EN.Certificate.SharedKeys.v22974, maskMove11), (EN.Certificate.SharedKeys.v23040, maskMove12), (EN.Certificate.SharedKeys.v22974, maskMove13), (EN.Certificate.SharedKeys.v23040, maskMove14), (EN.Certificate.SharedKeys.v23339, maskMove15), (EN.Certificate.SharedKeys.v23390, maskMove16), (EN.Certificate.SharedKeys.v23533, maskMove17), (EN.Certificate.SharedKeys.v23560, maskMove18), (EN.Certificate.SharedKeys.v23704, maskMove19), (EN.Certificate.SharedKeys.v23752, maskMove20), (EN.Certificate.SharedKeys.v23704, maskMove21), (EN.Certificate.SharedKeys.v23752, maskMove22), (EN.Certificate.SharedKeys.v23922, maskMove23), (EN.Certificate.SharedKeys.v23946, maskMove24), (EN.Certificate.SharedKeys.v23784, maskMove25), (EN.Certificate.SharedKeys.v23818, maskMove26), (EN.Certificate.SharedKeys.v23972, maskMove27), (EN.Certificate.SharedKeys.v24005, maskMove28), (EN.Certificate.SharedKeys.v23972, maskMove29), (EN.Certificate.SharedKeys.v24005, maskMove30), (EN.Certificate.SharedKeys.v24045, maskMove31), (EN.Certificate.SharedKeys.v24090, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (753259) 33554432, #[(⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04597, maskMove34), (EN.Certificate.SharedKeys.v21656, maskMove94), (EN.Certificate.SharedKeys.v21722, maskMove73), (EN.Certificate.SharedKeys.v22250, maskMove86), (EN.Certificate.SharedKeys.v22305, maskMove74), (EN.Certificate.SharedKeys.v22250, maskMove95), (EN.Certificate.SharedKeys.v22305, maskMove75), (EN.Certificate.SharedKeys.v22825, maskMove87), (EN.Certificate.SharedKeys.v22867, maskMove76), (EN.Certificate.SharedKeys.v22341, maskMove92), (EN.Certificate.SharedKeys.v22380, maskMove77), (EN.Certificate.SharedKeys.v22982, maskMove88), (EN.Certificate.SharedKeys.v23048, maskMove78), (EN.Certificate.SharedKeys.v22982, maskMove93), (EN.Certificate.SharedKeys.v23048, maskMove79), (EN.Certificate.SharedKeys.v23346, maskMove89), (EN.Certificate.SharedKeys.v23397, maskMove80), (EN.Certificate.SharedKeys.v23533, maskMove17), (EN.Certificate.SharedKeys.v23560, maskMove18), (EN.Certificate.SharedKeys.v23704, maskMove19), (EN.Certificate.SharedKeys.v23752, maskMove20), (EN.Certificate.SharedKeys.v23704, maskMove21), (EN.Certificate.SharedKeys.v23752, maskMove22), (EN.Certificate.SharedKeys.v23922, maskMove23), (EN.Certificate.SharedKeys.v23946, maskMove24), (EN.Certificate.SharedKeys.v23784, maskMove25), (EN.Certificate.SharedKeys.v23818, maskMove26), (EN.Certificate.SharedKeys.v23972, maskMove27), (EN.Certificate.SharedKeys.v24005, maskMove28), (EN.Certificate.SharedKeys.v23972, maskMove29), (EN.Certificate.SharedKeys.v24005, maskMove30), (EN.Certificate.SharedKeys.v24045, maskMove31), (EN.Certificate.SharedKeys.v24090, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-471933) 16777216, #[(⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04606, maskMove34), (EN.Certificate.SharedKeys.v16159, maskMove65), (EN.Certificate.SharedKeys.v16601, maskMove66), (EN.Certificate.SharedKeys.v16601, maskMove67), (EN.Certificate.SharedKeys.v17838, maskMove68), (EN.Certificate.SharedKeys.v16630, maskMove69), (EN.Certificate.SharedKeys.v17882, maskMove70), (EN.Certificate.SharedKeys.v17882, maskMove71), (EN.Certificate.SharedKeys.v21601, maskMove72), (EN.Certificate.SharedKeys.v21711, maskMove2), (EN.Certificate.SharedKeys.v22299, maskMove4), (EN.Certificate.SharedKeys.v22299, maskMove6), (EN.Certificate.SharedKeys.v22862, maskMove8), (EN.Certificate.SharedKeys.v22375, maskMove10), (EN.Certificate.SharedKeys.v23041, maskMove12), (EN.Certificate.SharedKeys.v23041, maskMove14), (EN.Certificate.SharedKeys.v23391, maskMove16), (EN.Certificate.SharedKeys.v21711, maskMove73), (EN.Certificate.SharedKeys.v22299, maskMove74), (EN.Certificate.SharedKeys.v22299, maskMove75), (EN.Certificate.SharedKeys.v22862, maskMove76), (EN.Certificate.SharedKeys.v22375, maskMove77), (EN.Certificate.SharedKeys.v23041, maskMove78), (EN.Certificate.SharedKeys.v23041, maskMove79), (EN.Certificate.SharedKeys.v23391, maskMove80), (EN.Certificate.SharedKeys.v23561, maskMove18), (EN.Certificate.SharedKeys.v23753, maskMove20), (EN.Certificate.SharedKeys.v23753, maskMove22), (EN.Certificate.SharedKeys.v23947, maskMove24), (EN.Certificate.SharedKeys.v23819, maskMove26), (EN.Certificate.SharedKeys.v24006, maskMove28), (EN.Certificate.SharedKeys.v24006, maskMove30), (EN.Certificate.SharedKeys.v24091, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (918949) 67108864, #[(⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04605, maskMove81), (EN.Certificate.SharedKeys.v16451, maskMove82), (EN.Certificate.SharedKeys.v16601, maskMove66), (EN.Certificate.SharedKeys.v17758, maskMove83), (EN.Certificate.SharedKeys.v17838, maskMove68), (EN.Certificate.SharedKeys.v17802, maskMove84), (EN.Certificate.SharedKeys.v17882, maskMove70), (EN.Certificate.SharedKeys.v21580, maskMove85), (EN.Certificate.SharedKeys.v21601, maskMove72), (EN.Certificate.SharedKeys.v22244, maskMove3), (EN.Certificate.SharedKeys.v22299, maskMove4), (EN.Certificate.SharedKeys.v22820, maskMove7), (EN.Certificate.SharedKeys.v22862, maskMove8), (EN.Certificate.SharedKeys.v22975, maskMove11), (EN.Certificate.SharedKeys.v23041, maskMove12), (EN.Certificate.SharedKeys.v23340, maskMove15), (EN.Certificate.SharedKeys.v23391, maskMove16), (EN.Certificate.SharedKeys.v22244, maskMove86), (EN.Certificate.SharedKeys.v22299, maskMove74), (EN.Certificate.SharedKeys.v22820, maskMove87), (EN.Certificate.SharedKeys.v22862, maskMove76), (EN.Certificate.SharedKeys.v22975, maskMove88), (EN.Certificate.SharedKeys.v23041, maskMove78), (EN.Certificate.SharedKeys.v23340, maskMove89), (EN.Certificate.SharedKeys.v23391, maskMove80), (EN.Certificate.SharedKeys.v23705, maskMove19), (EN.Certificate.SharedKeys.v23753, maskMove20), (EN.Certificate.SharedKeys.v23923, maskMove23), (EN.Certificate.SharedKeys.v23947, maskMove24), (EN.Certificate.SharedKeys.v23973, maskMove27), (EN.Certificate.SharedKeys.v24006, maskMove28), (EN.Certificate.SharedKeys.v24046, maskMove31), (EN.Certificate.SharedKeys.v24091, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (918949) 67108864, #[(⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03568
end
