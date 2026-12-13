module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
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
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03584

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
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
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

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2953087) 33554432, #[(⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04604, maskMove0), (EN.Certificate.SharedKeys.v16474, maskMove1), (EN.Certificate.SharedKeys.v16630, maskMove2), (EN.Certificate.SharedKeys.v17802, maskMove3), (EN.Certificate.SharedKeys.v17882, maskMove4), (EN.Certificate.SharedKeys.v17802, maskMove5), (EN.Certificate.SharedKeys.v17882, maskMove6), (EN.Certificate.SharedKeys.v21580, maskMove7), (EN.Certificate.SharedKeys.v21601, maskMove8), (EN.Certificate.SharedKeys.v22336, maskMove9), (EN.Certificate.SharedKeys.v22375, maskMove10), (EN.Certificate.SharedKeys.v22975, maskMove11), (EN.Certificate.SharedKeys.v23041, maskMove12), (EN.Certificate.SharedKeys.v22975, maskMove13), (EN.Certificate.SharedKeys.v23041, maskMove14), (EN.Certificate.SharedKeys.v23340, maskMove15), (EN.Certificate.SharedKeys.v23391, maskMove16), (EN.Certificate.SharedKeys.v22336, maskMove17), (EN.Certificate.SharedKeys.v22375, maskMove18), (EN.Certificate.SharedKeys.v22975, maskMove19), (EN.Certificate.SharedKeys.v23041, maskMove20), (EN.Certificate.SharedKeys.v22975, maskMove21), (EN.Certificate.SharedKeys.v23041, maskMove22), (EN.Certificate.SharedKeys.v23340, maskMove23), (EN.Certificate.SharedKeys.v23391, maskMove24), (EN.Certificate.SharedKeys.v23785, maskMove25), (EN.Certificate.SharedKeys.v23819, maskMove26), (EN.Certificate.SharedKeys.v23973, maskMove27), (EN.Certificate.SharedKeys.v24006, maskMove28), (EN.Certificate.SharedKeys.v23973, maskMove29), (EN.Certificate.SharedKeys.v24006, maskMove30), (EN.Certificate.SharedKeys.v24046, maskMove31), (EN.Certificate.SharedKeys.v24091, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1104593) 67108864, #[(⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04603, maskMove33), (EN.Certificate.SharedKeys.v21645, maskMove34), (EN.Certificate.SharedKeys.v21711, maskMove35), (EN.Certificate.SharedKeys.v22244, maskMove36), (EN.Certificate.SharedKeys.v22299, maskMove37), (EN.Certificate.SharedKeys.v22244, maskMove38), (EN.Certificate.SharedKeys.v22299, maskMove39), (EN.Certificate.SharedKeys.v22820, maskMove40), (EN.Certificate.SharedKeys.v22862, maskMove41), (EN.Certificate.SharedKeys.v22336, maskMove9), (EN.Certificate.SharedKeys.v22375, maskMove10), (EN.Certificate.SharedKeys.v22975, maskMove11), (EN.Certificate.SharedKeys.v23041, maskMove12), (EN.Certificate.SharedKeys.v22975, maskMove13), (EN.Certificate.SharedKeys.v23041, maskMove14), (EN.Certificate.SharedKeys.v23340, maskMove15), (EN.Certificate.SharedKeys.v23391, maskMove16), (EN.Certificate.SharedKeys.v23534, maskMove42), (EN.Certificate.SharedKeys.v23561, maskMove43), (EN.Certificate.SharedKeys.v23705, maskMove44), (EN.Certificate.SharedKeys.v23753, maskMove45), (EN.Certificate.SharedKeys.v23705, maskMove46), (EN.Certificate.SharedKeys.v23753, maskMove47), (EN.Certificate.SharedKeys.v23923, maskMove48), (EN.Certificate.SharedKeys.v23947, maskMove49), (EN.Certificate.SharedKeys.v23785, maskMove25), (EN.Certificate.SharedKeys.v23819, maskMove26), (EN.Certificate.SharedKeys.v23973, maskMove27), (EN.Certificate.SharedKeys.v24006, maskMove28), (EN.Certificate.SharedKeys.v23973, maskMove29), (EN.Certificate.SharedKeys.v24006, maskMove30), (EN.Certificate.SharedKeys.v24046, maskMove31), (EN.Certificate.SharedKeys.v24091, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1104593) 67108864, #[(⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-117431) 33554432, #[(⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6007, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02180, maskMove50), (EN.Certificate.SharedKeys.v04612, maskMove0), (EN.Certificate.SharedKeys.v06563, maskMove51), (EN.Certificate.SharedKeys.v06563, maskMove52), (EN.Certificate.SharedKeys.v09013, maskMove53), (EN.Certificate.SharedKeys.v06765, maskMove54), (EN.Certificate.SharedKeys.v09290, maskMove55), (EN.Certificate.SharedKeys.v09290, maskMove56), (EN.Certificate.SharedKeys.v12191, maskMove57), (EN.Certificate.SharedKeys.v12364, maskMove58), (EN.Certificate.SharedKeys.v12636, maskMove59), (EN.Certificate.SharedKeys.v12636, maskMove60), (EN.Certificate.SharedKeys.v13414, maskMove61), (EN.Certificate.SharedKeys.v12959, maskMove62), (EN.Certificate.SharedKeys.v13794, maskMove63), (EN.Certificate.SharedKeys.v13794, maskMove64), (EN.Certificate.SharedKeys.v14292, maskMove65)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-63545) 16777216, #[(⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02179, maskMove66), (EN.Certificate.SharedKeys.v05295, maskMove67), (EN.Certificate.SharedKeys.v06563, maskMove51), (EN.Certificate.SharedKeys.v07495, maskMove68), (EN.Certificate.SharedKeys.v09013, maskMove53), (EN.Certificate.SharedKeys.v08781, maskMove69), (EN.Certificate.SharedKeys.v09290, maskMove55), (EN.Certificate.SharedKeys.v12071, maskMove70), (EN.Certificate.SharedKeys.v12191, maskMove57), (EN.Certificate.SharedKeys.v09844, maskMove71), (EN.Certificate.SharedKeys.v12636, maskMove59), (EN.Certificate.SharedKeys.v10992, maskMove72), (EN.Certificate.SharedKeys.v13414, maskMove61), (EN.Certificate.SharedKeys.v13591, maskMove73), (EN.Certificate.SharedKeys.v13794, maskMove63), (EN.Certificate.SharedKeys.v14016, maskMove74), (EN.Certificate.SharedKeys.v14292, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-63545) 16777216, #[(⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (44535) 67108864, #[(⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02178, maskMove50), (EN.Certificate.SharedKeys.v05879, maskMove75), (EN.Certificate.SharedKeys.v06765, maskMove54), (EN.Certificate.SharedKeys.v08781, maskMove69), (EN.Certificate.SharedKeys.v09290, maskMove55), (EN.Certificate.SharedKeys.v08781, maskMove76), (EN.Certificate.SharedKeys.v09290, maskMove56), (EN.Certificate.SharedKeys.v12071, maskMove70), (EN.Certificate.SharedKeys.v12191, maskMove57), (EN.Certificate.SharedKeys.v12817, maskMove77), (EN.Certificate.SharedKeys.v12959, maskMove62), (EN.Certificate.SharedKeys.v13591, maskMove73), (EN.Certificate.SharedKeys.v13794, maskMove63), (EN.Certificate.SharedKeys.v13591, maskMove78), (EN.Certificate.SharedKeys.v13794, maskMove64), (EN.Certificate.SharedKeys.v14016, maskMove74), (EN.Certificate.SharedKeys.v14292, maskMove65)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3002535) 67108864, #[(⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02177, maskMove50), (EN.Certificate.SharedKeys.v08553, maskMove79), (EN.Certificate.SharedKeys.v12364, maskMove58), (EN.Certificate.SharedKeys.v09844, maskMove71), (EN.Certificate.SharedKeys.v12636, maskMove59), (EN.Certificate.SharedKeys.v09844, maskMove80), (EN.Certificate.SharedKeys.v12636, maskMove60), (EN.Certificate.SharedKeys.v10992, maskMove72), (EN.Certificate.SharedKeys.v13414, maskMove61), (EN.Certificate.SharedKeys.v12817, maskMove77), (EN.Certificate.SharedKeys.v12959, maskMove62), (EN.Certificate.SharedKeys.v13591, maskMove73), (EN.Certificate.SharedKeys.v13794, maskMove63), (EN.Certificate.SharedKeys.v13591, maskMove78), (EN.Certificate.SharedKeys.v13794, maskMove64), (EN.Certificate.SharedKeys.v14016, maskMove74), (EN.Certificate.SharedKeys.v14292, maskMove65)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-13065) 67108864, #[(⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04612, maskMove0), (EN.Certificate.SharedKeys.v16160, maskMove81), (EN.Certificate.SharedKeys.v16602, maskMove82), (EN.Certificate.SharedKeys.v16602, maskMove83), (EN.Certificate.SharedKeys.v17839, maskMove84), (EN.Certificate.SharedKeys.v16633, maskMove2), (EN.Certificate.SharedKeys.v17884, maskMove4), (EN.Certificate.SharedKeys.v17884, maskMove6), (EN.Certificate.SharedKeys.v21602, maskMove8), (EN.Certificate.SharedKeys.v21713, maskMove35), (EN.Certificate.SharedKeys.v22302, maskMove37), (EN.Certificate.SharedKeys.v22302, maskMove39), (EN.Certificate.SharedKeys.v22865, maskMove41), (EN.Certificate.SharedKeys.v22379, maskMove10), (EN.Certificate.SharedKeys.v23046, maskMove12), (EN.Certificate.SharedKeys.v23046, maskMove14), (EN.Certificate.SharedKeys.v23395, maskMove16), (EN.Certificate.SharedKeys.v21724, maskMove85), (EN.Certificate.SharedKeys.v22308, maskMove86), (EN.Certificate.SharedKeys.v22308, maskMove87), (EN.Certificate.SharedKeys.v22870, maskMove88), (EN.Certificate.SharedKeys.v22384, maskMove18), (EN.Certificate.SharedKeys.v23053, maskMove20), (EN.Certificate.SharedKeys.v23053, maskMove22), (EN.Certificate.SharedKeys.v23401, maskMove24), (EN.Certificate.SharedKeys.v23564, maskMove43), (EN.Certificate.SharedKeys.v23757, maskMove45), (EN.Certificate.SharedKeys.v23757, maskMove47), (EN.Certificate.SharedKeys.v23950, maskMove49), (EN.Certificate.SharedKeys.v23824, maskMove26), (EN.Certificate.SharedKeys.v24010, maskMove28), (EN.Certificate.SharedKeys.v24010, maskMove30), (EN.Certificate.SharedKeys.v24092, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-94233) 16777216, #[(⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04611, maskMove89), (EN.Certificate.SharedKeys.v16452, maskMove90), (EN.Certificate.SharedKeys.v16602, maskMove82), (EN.Certificate.SharedKeys.v17759, maskMove91), (EN.Certificate.SharedKeys.v17839, maskMove84), (EN.Certificate.SharedKeys.v17804, maskMove3), (EN.Certificate.SharedKeys.v17884, maskMove4), (EN.Certificate.SharedKeys.v21581, maskMove7), (EN.Certificate.SharedKeys.v21602, maskMove8), (EN.Certificate.SharedKeys.v22247, maskMove36), (EN.Certificate.SharedKeys.v22302, maskMove37), (EN.Certificate.SharedKeys.v22823, maskMove40), (EN.Certificate.SharedKeys.v22865, maskMove41), (EN.Certificate.SharedKeys.v22980, maskMove11), (EN.Certificate.SharedKeys.v23046, maskMove12), (EN.Certificate.SharedKeys.v23344, maskMove15), (EN.Certificate.SharedKeys.v23395, maskMove16), (EN.Certificate.SharedKeys.v22253, maskMove92), (EN.Certificate.SharedKeys.v22308, maskMove86), (EN.Certificate.SharedKeys.v22828, maskMove93), (EN.Certificate.SharedKeys.v22870, maskMove88), (EN.Certificate.SharedKeys.v22987, maskMove19), (EN.Certificate.SharedKeys.v23053, maskMove20), (EN.Certificate.SharedKeys.v23350, maskMove23), (EN.Certificate.SharedKeys.v23401, maskMove24), (EN.Certificate.SharedKeys.v23709, maskMove44), (EN.Certificate.SharedKeys.v23757, maskMove45), (EN.Certificate.SharedKeys.v23926, maskMove48), (EN.Certificate.SharedKeys.v23950, maskMove49), (EN.Certificate.SharedKeys.v23977, maskMove27), (EN.Certificate.SharedKeys.v24010, maskMove28), (EN.Certificate.SharedKeys.v24047, maskMove31), (EN.Certificate.SharedKeys.v24092, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-94233) 16777216, #[(⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1511873) 67108864, #[(⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04610, maskMove0), (EN.Certificate.SharedKeys.v16477, maskMove1), (EN.Certificate.SharedKeys.v16633, maskMove2), (EN.Certificate.SharedKeys.v17804, maskMove3), (EN.Certificate.SharedKeys.v17884, maskMove4), (EN.Certificate.SharedKeys.v17804, maskMove5), (EN.Certificate.SharedKeys.v17884, maskMove6), (EN.Certificate.SharedKeys.v21581, maskMove7), (EN.Certificate.SharedKeys.v21602, maskMove8), (EN.Certificate.SharedKeys.v22340, maskMove9), (EN.Certificate.SharedKeys.v22379, maskMove10), (EN.Certificate.SharedKeys.v22980, maskMove11), (EN.Certificate.SharedKeys.v23046, maskMove12), (EN.Certificate.SharedKeys.v22980, maskMove13), (EN.Certificate.SharedKeys.v23046, maskMove14), (EN.Certificate.SharedKeys.v23344, maskMove15), (EN.Certificate.SharedKeys.v23395, maskMove16), (EN.Certificate.SharedKeys.v22345, maskMove17), (EN.Certificate.SharedKeys.v22384, maskMove18), (EN.Certificate.SharedKeys.v22987, maskMove19), (EN.Certificate.SharedKeys.v23053, maskMove20), (EN.Certificate.SharedKeys.v22987, maskMove21), (EN.Certificate.SharedKeys.v23053, maskMove22), (EN.Certificate.SharedKeys.v23350, maskMove23), (EN.Certificate.SharedKeys.v23401, maskMove24), (EN.Certificate.SharedKeys.v23790, maskMove25), (EN.Certificate.SharedKeys.v23824, maskMove26), (EN.Certificate.SharedKeys.v23977, maskMove27), (EN.Certificate.SharedKeys.v24010, maskMove28), (EN.Certificate.SharedKeys.v23977, maskMove29), (EN.Certificate.SharedKeys.v24010, maskMove30), (EN.Certificate.SharedKeys.v24047, maskMove31), (EN.Certificate.SharedKeys.v24092, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-76723) 8388608, #[(⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04609, maskMove0), (EN.Certificate.SharedKeys.v21647, maskMove34), (EN.Certificate.SharedKeys.v21713, maskMove35), (EN.Certificate.SharedKeys.v22247, maskMove36), (EN.Certificate.SharedKeys.v22302, maskMove37), (EN.Certificate.SharedKeys.v22247, maskMove38), (EN.Certificate.SharedKeys.v22302, maskMove39), (EN.Certificate.SharedKeys.v22823, maskMove40), (EN.Certificate.SharedKeys.v22865, maskMove41), (EN.Certificate.SharedKeys.v22340, maskMove9), (EN.Certificate.SharedKeys.v22379, maskMove10), (EN.Certificate.SharedKeys.v22980, maskMove11), (EN.Certificate.SharedKeys.v23046, maskMove12), (EN.Certificate.SharedKeys.v22980, maskMove13), (EN.Certificate.SharedKeys.v23046, maskMove14), (EN.Certificate.SharedKeys.v23344, maskMove15), (EN.Certificate.SharedKeys.v23395, maskMove16), (EN.Certificate.SharedKeys.v23537, maskMove42), (EN.Certificate.SharedKeys.v23564, maskMove43), (EN.Certificate.SharedKeys.v23709, maskMove44), (EN.Certificate.SharedKeys.v23757, maskMove45), (EN.Certificate.SharedKeys.v23709, maskMove46), (EN.Certificate.SharedKeys.v23757, maskMove47), (EN.Certificate.SharedKeys.v23926, maskMove48), (EN.Certificate.SharedKeys.v23950, maskMove49), (EN.Certificate.SharedKeys.v23790, maskMove25), (EN.Certificate.SharedKeys.v23824, maskMove26), (EN.Certificate.SharedKeys.v23977, maskMove27), (EN.Certificate.SharedKeys.v24010, maskMove28), (EN.Certificate.SharedKeys.v23977, maskMove29), (EN.Certificate.SharedKeys.v24010, maskMove30), (EN.Certificate.SharedKeys.v24047, maskMove31), (EN.Certificate.SharedKeys.v24092, maskMove32)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1786967) 67108864, #[(⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04608, maskMove0), (EN.Certificate.SharedKeys.v21658, maskMove94), (EN.Certificate.SharedKeys.v21724, maskMove85), (EN.Certificate.SharedKeys.v22253, maskMove92), (EN.Certificate.SharedKeys.v22308, maskMove86), (EN.Certificate.SharedKeys.v22253, maskMove95), (EN.Certificate.SharedKeys.v22308, maskMove87), (EN.Certificate.SharedKeys.v22828, maskMove93), (EN.Certificate.SharedKeys.v22870, maskMove88), (EN.Certificate.SharedKeys.v22345, maskMove17), (EN.Certificate.SharedKeys.v22384, maskMove18), (EN.Certificate.SharedKeys.v22987, maskMove19), (EN.Certificate.SharedKeys.v23053, maskMove20), (EN.Certificate.SharedKeys.v22987, maskMove21), (EN.Certificate.SharedKeys.v23053, maskMove22), (EN.Certificate.SharedKeys.v23350, maskMove23), (EN.Certificate.SharedKeys.v23401, maskMove24), (EN.Certificate.SharedKeys.v23537, maskMove42), (EN.Certificate.SharedKeys.v23564, maskMove43), (EN.Certificate.SharedKeys.v23709, maskMove44), (EN.Certificate.SharedKeys.v23757, maskMove45), (EN.Certificate.SharedKeys.v23709, maskMove46), (EN.Certificate.SharedKeys.v23757, maskMove47), (EN.Certificate.SharedKeys.v23926, maskMove48), (EN.Certificate.SharedKeys.v23950, maskMove49), (EN.Certificate.SharedKeys.v23790, maskMove25), (EN.Certificate.SharedKeys.v23824, maskMove26), (EN.Certificate.SharedKeys.v23977, maskMove27), (EN.Certificate.SharedKeys.v24010, maskMove28), (EN.Certificate.SharedKeys.v23977, maskMove29), (EN.Certificate.SharedKeys.v24010, maskMove30), (EN.Certificate.SharedKeys.v24047, maskMove31), (EN.Certificate.SharedKeys.v24092, maskMove32)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-504637) 33554432, #[(⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02201, maskMove50), (EN.Certificate.SharedKeys.v04619, maskMove0), (EN.Certificate.SharedKeys.v06570, maskMove51), (EN.Certificate.SharedKeys.v06584, maskMove52), (EN.Certificate.SharedKeys.v09027, maskMove53), (EN.Certificate.SharedKeys.v06753, maskMove54), (EN.Certificate.SharedKeys.v09283, maskMove55), (EN.Certificate.SharedKeys.v09297, maskMove56), (EN.Certificate.SharedKeys.v12197, maskMove57), (EN.Certificate.SharedKeys.v12371, maskMove58), (EN.Certificate.SharedKeys.v12727, maskMove59), (EN.Certificate.SharedKeys.v12734, maskMove96), (EN.Certificate.SharedKeys.v13457, maskMove61), (EN.Certificate.SharedKeys.v12953, maskMove62), (EN.Certificate.SharedKeys.v13787, maskMove63), (EN.Certificate.SharedKeys.v13801, maskMove64), (EN.Certificate.SharedKeys.v14299, maskMove65)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-538591) 33554432, #[(⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02200, maskMove50), (EN.Certificate.SharedKeys.v05330, maskMove67), (EN.Certificate.SharedKeys.v06570, maskMove51), (EN.Certificate.SharedKeys.v07556, maskMove68), (EN.Certificate.SharedKeys.v09027, maskMove53), (EN.Certificate.SharedKeys.v08774, maskMove69), (EN.Certificate.SharedKeys.v09283, maskMove55), (EN.Certificate.SharedKeys.v12078, maskMove70), (EN.Certificate.SharedKeys.v12197, maskMove57), (EN.Certificate.SharedKeys.v09970, maskMove71), (EN.Certificate.SharedKeys.v12727, maskMove59), (EN.Certificate.SharedKeys.v11061, maskMove72), (EN.Certificate.SharedKeys.v13457, maskMove61), (EN.Certificate.SharedKeys.v13584, maskMove73), (EN.Certificate.SharedKeys.v13787, maskMove63), (EN.Certificate.SharedKeys.v14023, maskMove74), (EN.Certificate.SharedKeys.v14299, maskMove65)]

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

end EN.Certificate.ReplayDegreeRows.Rows03584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050843
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-7258167) 67108864, #[(⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02199, maskMove0), (EN.Certificate.SharedKeys.v05400, maskMove1), (EN.Certificate.SharedKeys.v06584, maskMove2), (EN.Certificate.SharedKeys.v07556, maskMove3), (EN.Certificate.SharedKeys.v09027, maskMove4), (EN.Certificate.SharedKeys.v08795, maskMove5), (EN.Certificate.SharedKeys.v09297, maskMove6), (EN.Certificate.SharedKeys.v12078, maskMove7), (EN.Certificate.SharedKeys.v12197, maskMove8), (EN.Certificate.SharedKeys.v10019, maskMove9), (EN.Certificate.SharedKeys.v12734, maskMove10), (EN.Certificate.SharedKeys.v11061, maskMove11), (EN.Certificate.SharedKeys.v13457, maskMove12), (EN.Certificate.SharedKeys.v13598, maskMove13), (EN.Certificate.SharedKeys.v13801, maskMove14), (EN.Certificate.SharedKeys.v14023, maskMove15), (EN.Certificate.SharedKeys.v14299, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2049217) 33554432, #[(⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02198, maskMove0), (EN.Certificate.SharedKeys.v05855, maskMove17), (EN.Certificate.SharedKeys.v06753, maskMove18), (EN.Certificate.SharedKeys.v08774, maskMove19), (EN.Certificate.SharedKeys.v09283, maskMove20), (EN.Certificate.SharedKeys.v08795, maskMove5), (EN.Certificate.SharedKeys.v09297, maskMove6), (EN.Certificate.SharedKeys.v12078, maskMove7), (EN.Certificate.SharedKeys.v12197, maskMove8), (EN.Certificate.SharedKeys.v12770, maskMove21), (EN.Certificate.SharedKeys.v12953, maskMove22), (EN.Certificate.SharedKeys.v13584, maskMove23), (EN.Certificate.SharedKeys.v13787, maskMove24), (EN.Certificate.SharedKeys.v13598, maskMove13), (EN.Certificate.SharedKeys.v13801, maskMove14), (EN.Certificate.SharedKeys.v14023, maskMove15), (EN.Certificate.SharedKeys.v14299, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-7744715) 67108864, #[(⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02197, maskMove0), (EN.Certificate.SharedKeys.v08566, maskMove25), (EN.Certificate.SharedKeys.v12371, maskMove26), (EN.Certificate.SharedKeys.v09970, maskMove27), (EN.Certificate.SharedKeys.v12727, maskMove28), (EN.Certificate.SharedKeys.v10019, maskMove9), (EN.Certificate.SharedKeys.v12734, maskMove10), (EN.Certificate.SharedKeys.v11061, maskMove11), (EN.Certificate.SharedKeys.v13457, maskMove12), (EN.Certificate.SharedKeys.v12770, maskMove21), (EN.Certificate.SharedKeys.v12953, maskMove22), (EN.Certificate.SharedKeys.v13584, maskMove23), (EN.Certificate.SharedKeys.v13787, maskMove24), (EN.Certificate.SharedKeys.v13598, maskMove13), (EN.Certificate.SharedKeys.v13801, maskMove14), (EN.Certificate.SharedKeys.v14023, maskMove15), (EN.Certificate.SharedKeys.v14299, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-711899) 33554432, #[(⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04619, maskMove29), (EN.Certificate.SharedKeys.v16161, maskMove30), (EN.Certificate.SharedKeys.v16603, maskMove31), (EN.Certificate.SharedKeys.v16605, maskMove32), (EN.Certificate.SharedKeys.v17841, maskMove33), (EN.Certificate.SharedKeys.v16631, maskMove34), (EN.Certificate.SharedKeys.v17883, maskMove35), (EN.Certificate.SharedKeys.v17885, maskMove36), (EN.Certificate.SharedKeys.v21603, maskMove37), (EN.Certificate.SharedKeys.v21714, maskMove38), (EN.Certificate.SharedKeys.v22303, maskMove39), (EN.Certificate.SharedKeys.v22304, maskMove40), (EN.Certificate.SharedKeys.v22866, maskMove41), (EN.Certificate.SharedKeys.v22378, maskMove42), (EN.Certificate.SharedKeys.v23045, maskMove43), (EN.Certificate.SharedKeys.v23047, maskMove44), (EN.Certificate.SharedKeys.v23396, maskMove45), (EN.Certificate.SharedKeys.v21725, maskMove46), (EN.Certificate.SharedKeys.v22309, maskMove47), (EN.Certificate.SharedKeys.v22310, maskMove48), (EN.Certificate.SharedKeys.v22871, maskMove49), (EN.Certificate.SharedKeys.v22383, maskMove50), (EN.Certificate.SharedKeys.v23052, maskMove51), (EN.Certificate.SharedKeys.v23054, maskMove52), (EN.Certificate.SharedKeys.v23402, maskMove53), (EN.Certificate.SharedKeys.v23565, maskMove54), (EN.Certificate.SharedKeys.v23758, maskMove55), (EN.Certificate.SharedKeys.v23759, maskMove56), (EN.Certificate.SharedKeys.v23951, maskMove57), (EN.Certificate.SharedKeys.v23823, maskMove58), (EN.Certificate.SharedKeys.v24009, maskMove59), (EN.Certificate.SharedKeys.v24011, maskMove60), (EN.Certificate.SharedKeys.v24093, maskMove61)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1695995) 67108864, #[(⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04618, maskMove29), (EN.Certificate.SharedKeys.v16453, maskMove62), (EN.Certificate.SharedKeys.v16603, maskMove31), (EN.Certificate.SharedKeys.v17760, maskMove63), (EN.Certificate.SharedKeys.v17841, maskMove33), (EN.Certificate.SharedKeys.v17803, maskMove64), (EN.Certificate.SharedKeys.v17883, maskMove35), (EN.Certificate.SharedKeys.v21582, maskMove65), (EN.Certificate.SharedKeys.v21603, maskMove37), (EN.Certificate.SharedKeys.v22248, maskMove66), (EN.Certificate.SharedKeys.v22303, maskMove39), (EN.Certificate.SharedKeys.v22824, maskMove67), (EN.Certificate.SharedKeys.v22866, maskMove41), (EN.Certificate.SharedKeys.v22979, maskMove68), (EN.Certificate.SharedKeys.v23045, maskMove43), (EN.Certificate.SharedKeys.v23345, maskMove69), (EN.Certificate.SharedKeys.v23396, maskMove45), (EN.Certificate.SharedKeys.v22254, maskMove70), (EN.Certificate.SharedKeys.v22309, maskMove47), (EN.Certificate.SharedKeys.v22829, maskMove71), (EN.Certificate.SharedKeys.v22871, maskMove49), (EN.Certificate.SharedKeys.v22986, maskMove72), (EN.Certificate.SharedKeys.v23052, maskMove51), (EN.Certificate.SharedKeys.v23351, maskMove73), (EN.Certificate.SharedKeys.v23402, maskMove53), (EN.Certificate.SharedKeys.v23710, maskMove74), (EN.Certificate.SharedKeys.v23758, maskMove55), (EN.Certificate.SharedKeys.v23927, maskMove75), (EN.Certificate.SharedKeys.v23951, maskMove57), (EN.Certificate.SharedKeys.v23976, maskMove76), (EN.Certificate.SharedKeys.v24009, maskMove59), (EN.Certificate.SharedKeys.v24048, maskMove77), (EN.Certificate.SharedKeys.v24093, maskMove61)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (951253) 67108864, #[(⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04617, maskMove29), (EN.Certificate.SharedKeys.v16455, maskMove78), (EN.Certificate.SharedKeys.v16605, maskMove32), (EN.Certificate.SharedKeys.v17760, maskMove63), (EN.Certificate.SharedKeys.v17841, maskMove33), (EN.Certificate.SharedKeys.v17806, maskMove79), (EN.Certificate.SharedKeys.v17885, maskMove36), (EN.Certificate.SharedKeys.v21582, maskMove65), (EN.Certificate.SharedKeys.v21603, maskMove37), (EN.Certificate.SharedKeys.v22249, maskMove80), (EN.Certificate.SharedKeys.v22304, maskMove40), (EN.Certificate.SharedKeys.v22824, maskMove67), (EN.Certificate.SharedKeys.v22866, maskMove41), (EN.Certificate.SharedKeys.v22981, maskMove81), (EN.Certificate.SharedKeys.v23047, maskMove44), (EN.Certificate.SharedKeys.v23345, maskMove69), (EN.Certificate.SharedKeys.v23396, maskMove45), (EN.Certificate.SharedKeys.v22255, maskMove82), (EN.Certificate.SharedKeys.v22310, maskMove48), (EN.Certificate.SharedKeys.v22829, maskMove71), (EN.Certificate.SharedKeys.v22871, maskMove49), (EN.Certificate.SharedKeys.v22988, maskMove83), (EN.Certificate.SharedKeys.v23054, maskMove52), (EN.Certificate.SharedKeys.v23351, maskMove73), (EN.Certificate.SharedKeys.v23402, maskMove53), (EN.Certificate.SharedKeys.v23711, maskMove84), (EN.Certificate.SharedKeys.v23759, maskMove56), (EN.Certificate.SharedKeys.v23927, maskMove75), (EN.Certificate.SharedKeys.v23951, maskMove57), (EN.Certificate.SharedKeys.v23978, maskMove85), (EN.Certificate.SharedKeys.v24011, maskMove60), (EN.Certificate.SharedKeys.v24048, maskMove77), (EN.Certificate.SharedKeys.v24093, maskMove61)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-12773) 33554432, #[(⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04616, maskMove29), (EN.Certificate.SharedKeys.v16475, maskMove86), (EN.Certificate.SharedKeys.v16631, maskMove34), (EN.Certificate.SharedKeys.v17803, maskMove64), (EN.Certificate.SharedKeys.v17883, maskMove35), (EN.Certificate.SharedKeys.v17806, maskMove79), (EN.Certificate.SharedKeys.v17885, maskMove36), (EN.Certificate.SharedKeys.v21582, maskMove65), (EN.Certificate.SharedKeys.v21603, maskMove37), (EN.Certificate.SharedKeys.v22339, maskMove87), (EN.Certificate.SharedKeys.v22378, maskMove42), (EN.Certificate.SharedKeys.v22979, maskMove68), (EN.Certificate.SharedKeys.v23045, maskMove43), (EN.Certificate.SharedKeys.v22981, maskMove81), (EN.Certificate.SharedKeys.v23047, maskMove44), (EN.Certificate.SharedKeys.v23345, maskMove69), (EN.Certificate.SharedKeys.v23396, maskMove45), (EN.Certificate.SharedKeys.v22344, maskMove88), (EN.Certificate.SharedKeys.v22383, maskMove50), (EN.Certificate.SharedKeys.v22986, maskMove72), (EN.Certificate.SharedKeys.v23052, maskMove51), (EN.Certificate.SharedKeys.v22988, maskMove83), (EN.Certificate.SharedKeys.v23054, maskMove52), (EN.Certificate.SharedKeys.v23351, maskMove73), (EN.Certificate.SharedKeys.v23402, maskMove53), (EN.Certificate.SharedKeys.v23789, maskMove89), (EN.Certificate.SharedKeys.v23823, maskMove58), (EN.Certificate.SharedKeys.v23976, maskMove76), (EN.Certificate.SharedKeys.v24009, maskMove59), (EN.Certificate.SharedKeys.v23978, maskMove85), (EN.Certificate.SharedKeys.v24011, maskMove60), (EN.Certificate.SharedKeys.v24048, maskMove77), (EN.Certificate.SharedKeys.v24093, maskMove61)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1588441) 33554432, #[(⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04615, maskMove29), (EN.Certificate.SharedKeys.v21648, maskMove90), (EN.Certificate.SharedKeys.v21714, maskMove38), (EN.Certificate.SharedKeys.v22248, maskMove66), (EN.Certificate.SharedKeys.v22303, maskMove39), (EN.Certificate.SharedKeys.v22249, maskMove80), (EN.Certificate.SharedKeys.v22304, maskMove40), (EN.Certificate.SharedKeys.v22824, maskMove67), (EN.Certificate.SharedKeys.v22866, maskMove41), (EN.Certificate.SharedKeys.v22339, maskMove87), (EN.Certificate.SharedKeys.v22378, maskMove42), (EN.Certificate.SharedKeys.v22979, maskMove68), (EN.Certificate.SharedKeys.v23045, maskMove43), (EN.Certificate.SharedKeys.v22981, maskMove81), (EN.Certificate.SharedKeys.v23047, maskMove44), (EN.Certificate.SharedKeys.v23345, maskMove69), (EN.Certificate.SharedKeys.v23396, maskMove45), (EN.Certificate.SharedKeys.v23538, maskMove91), (EN.Certificate.SharedKeys.v23565, maskMove54), (EN.Certificate.SharedKeys.v23710, maskMove74), (EN.Certificate.SharedKeys.v23758, maskMove55), (EN.Certificate.SharedKeys.v23711, maskMove84), (EN.Certificate.SharedKeys.v23759, maskMove56), (EN.Certificate.SharedKeys.v23927, maskMove75), (EN.Certificate.SharedKeys.v23951, maskMove57), (EN.Certificate.SharedKeys.v23789, maskMove89), (EN.Certificate.SharedKeys.v23823, maskMove58), (EN.Certificate.SharedKeys.v23976, maskMove76), (EN.Certificate.SharedKeys.v24009, maskMove59), (EN.Certificate.SharedKeys.v23978, maskMove85), (EN.Certificate.SharedKeys.v24011, maskMove60), (EN.Certificate.SharedKeys.v24048, maskMove77), (EN.Certificate.SharedKeys.v24093, maskMove61)]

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
  replayPatternAt 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (97325) 67108864, #[(⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04614, maskMove29), (EN.Certificate.SharedKeys.v21659, maskMove92), (EN.Certificate.SharedKeys.v21725, maskMove46), (EN.Certificate.SharedKeys.v22254, maskMove70), (EN.Certificate.SharedKeys.v22309, maskMove47), (EN.Certificate.SharedKeys.v22255, maskMove82), (EN.Certificate.SharedKeys.v22310, maskMove48), (EN.Certificate.SharedKeys.v22829, maskMove71), (EN.Certificate.SharedKeys.v22871, maskMove49), (EN.Certificate.SharedKeys.v22344, maskMove88), (EN.Certificate.SharedKeys.v22383, maskMove50), (EN.Certificate.SharedKeys.v22986, maskMove72), (EN.Certificate.SharedKeys.v23052, maskMove51), (EN.Certificate.SharedKeys.v22988, maskMove83), (EN.Certificate.SharedKeys.v23054, maskMove52), (EN.Certificate.SharedKeys.v23351, maskMove73), (EN.Certificate.SharedKeys.v23402, maskMove53), (EN.Certificate.SharedKeys.v23538, maskMove91), (EN.Certificate.SharedKeys.v23565, maskMove54), (EN.Certificate.SharedKeys.v23710, maskMove74), (EN.Certificate.SharedKeys.v23758, maskMove55), (EN.Certificate.SharedKeys.v23711, maskMove84), (EN.Certificate.SharedKeys.v23759, maskMove56), (EN.Certificate.SharedKeys.v23927, maskMove75), (EN.Certificate.SharedKeys.v23951, maskMove57), (EN.Certificate.SharedKeys.v23789, maskMove89), (EN.Certificate.SharedKeys.v23823, maskMove58), (EN.Certificate.SharedKeys.v23976, maskMove76), (EN.Certificate.SharedKeys.v24009, maskMove59), (EN.Certificate.SharedKeys.v23978, maskMove85), (EN.Certificate.SharedKeys.v24011, maskMove60), (EN.Certificate.SharedKeys.v24048, maskMove77), (EN.Certificate.SharedKeys.v24093, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-52913) 4194304, #[(⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00527, maskMove93), (EN.Certificate.SharedKeys.v02217, maskMove94), (EN.Certificate.SharedKeys.v02794, maskMove95), (EN.Certificate.SharedKeys.v02794, maskMove96), (EN.Certificate.SharedKeys.v03279, maskMove97), (EN.Certificate.SharedKeys.v03272, maskMove98), (EN.Certificate.SharedKeys.v03522, maskMove99), (EN.Certificate.SharedKeys.v03522, maskMove100), (EN.Certificate.SharedKeys.v03643, maskMove101)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (21373) 16777216, #[(⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00532, maskMove102), (EN.Certificate.SharedKeys.v01451, maskMove103), (EN.Certificate.SharedKeys.v01753, maskMove104), (EN.Certificate.SharedKeys.v02787, maskMove105), (EN.Certificate.SharedKeys.v03276, maskMove106), (EN.Certificate.SharedKeys.v02794, maskMove95), (EN.Certificate.SharedKeys.v03279, maskMove97), (EN.Certificate.SharedKeys.v03522, maskMove99), (EN.Certificate.SharedKeys.v03643, maskMove101)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (21373) 16777216, #[(⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-513459) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00529, maskMove93), (EN.Certificate.SharedKeys.v02207, maskMove107), (EN.Certificate.SharedKeys.v02787, maskMove105), (EN.Certificate.SharedKeys.v02787, maskMove108), (EN.Certificate.SharedKeys.v03276, maskMove106), (EN.Certificate.SharedKeys.v03272, maskMove98), (EN.Certificate.SharedKeys.v03522, maskMove99), (EN.Certificate.SharedKeys.v03522, maskMove100), (EN.Certificate.SharedKeys.v03643, maskMove101)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-33843) 16777216, #[(⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02217, maskMove0), (EN.Certificate.SharedKeys.v04624, maskMove29), (EN.Certificate.SharedKeys.v06591, maskMove109), (EN.Certificate.SharedKeys.v06591, maskMove2), (EN.Certificate.SharedKeys.v09033, maskMove4), (EN.Certificate.SharedKeys.v06810, maskMove18), (EN.Certificate.SharedKeys.v09324, maskMove20), (EN.Certificate.SharedKeys.v09324, maskMove6), (EN.Certificate.SharedKeys.v12203, maskMove8), (EN.Certificate.SharedKeys.v12427, maskMove26), (EN.Certificate.SharedKeys.v12590, maskMove28), (EN.Certificate.SharedKeys.v12590, maskMove110), (EN.Certificate.SharedKeys.v13392, maskMove111), (EN.Certificate.SharedKeys.v13029, maskMove22), (EN.Certificate.SharedKeys.v13807, maskMove112), (EN.Certificate.SharedKeys.v13807, maskMove113), (EN.Certificate.SharedKeys.v14305, maskMove16)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (12207) 33554432, #[(⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02216, maskMove114), (EN.Certificate.SharedKeys.v05267, maskMove115), (EN.Certificate.SharedKeys.v06591, maskMove109), (EN.Certificate.SharedKeys.v07477, maskMove3), (EN.Certificate.SharedKeys.v09033, maskMove4), (EN.Certificate.SharedKeys.v08844, maskMove19), (EN.Certificate.SharedKeys.v09324, maskMove20), (EN.Certificate.SharedKeys.v12088, maskMove7), (EN.Certificate.SharedKeys.v12203, maskMove8), (EN.Certificate.SharedKeys.v09802, maskMove27), (EN.Certificate.SharedKeys.v12590, maskMove28), (EN.Certificate.SharedKeys.v10973, maskMove116), (EN.Certificate.SharedKeys.v13392, maskMove111), (EN.Certificate.SharedKeys.v13604, maskMove117), (EN.Certificate.SharedKeys.v13807, maskMove112), (EN.Certificate.SharedKeys.v14029, maskMove15), (EN.Certificate.SharedKeys.v14305, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (12207) 33554432, #[(⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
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
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[1, 3, 2, 4, 5, 6, 0], #[6, 0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[1, 3, 2, 4, 5, 6, 0], #[6, 0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (625537) 67108864, #[(⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02215, maskMove0), (EN.Certificate.SharedKeys.v05883, maskMove1), (EN.Certificate.SharedKeys.v06810, maskMove2), (EN.Certificate.SharedKeys.v08844, maskMove3), (EN.Certificate.SharedKeys.v09324, maskMove4), (EN.Certificate.SharedKeys.v08844, maskMove5), (EN.Certificate.SharedKeys.v09324, maskMove6), (EN.Certificate.SharedKeys.v12088, maskMove7), (EN.Certificate.SharedKeys.v12203, maskMove8), (EN.Certificate.SharedKeys.v12829, maskMove9), (EN.Certificate.SharedKeys.v13029, maskMove10), (EN.Certificate.SharedKeys.v13604, maskMove11), (EN.Certificate.SharedKeys.v13807, maskMove12), (EN.Certificate.SharedKeys.v13604, maskMove13), (EN.Certificate.SharedKeys.v13807, maskMove14), (EN.Certificate.SharedKeys.v14029, maskMove15), (EN.Certificate.SharedKeys.v14305, maskMove16)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-143709) 16777216, #[(⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02214, maskMove0), (EN.Certificate.SharedKeys.v08599, maskMove17), (EN.Certificate.SharedKeys.v12427, maskMove18), (EN.Certificate.SharedKeys.v09802, maskMove19), (EN.Certificate.SharedKeys.v12590, maskMove20), (EN.Certificate.SharedKeys.v09802, maskMove21), (EN.Certificate.SharedKeys.v12590, maskMove22), (EN.Certificate.SharedKeys.v10973, maskMove23), (EN.Certificate.SharedKeys.v13392, maskMove24), (EN.Certificate.SharedKeys.v12829, maskMove9), (EN.Certificate.SharedKeys.v13029, maskMove10), (EN.Certificate.SharedKeys.v13604, maskMove11), (EN.Certificate.SharedKeys.v13807, maskMove12), (EN.Certificate.SharedKeys.v13604, maskMove13), (EN.Certificate.SharedKeys.v13807, maskMove14), (EN.Certificate.SharedKeys.v14029, maskMove15), (EN.Certificate.SharedKeys.v14305, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-53345) 16777216, #[(⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04624, maskMove25), (EN.Certificate.SharedKeys.v16162, maskMove26), (EN.Certificate.SharedKeys.v16606, maskMove27), (EN.Certificate.SharedKeys.v16606, maskMove28), (EN.Certificate.SharedKeys.v17842, maskMove29), (EN.Certificate.SharedKeys.v16640, maskMove30), (EN.Certificate.SharedKeys.v17889, maskMove31), (EN.Certificate.SharedKeys.v17889, maskMove32), (EN.Certificate.SharedKeys.v21604, maskMove33), (EN.Certificate.SharedKeys.v21729, maskMove34), (EN.Certificate.SharedKeys.v22320, maskMove35), (EN.Certificate.SharedKeys.v22320, maskMove36), (EN.Certificate.SharedKeys.v22881, maskMove37), (EN.Certificate.SharedKeys.v22395, maskMove38), (EN.Certificate.SharedKeys.v23073, maskMove39), (EN.Certificate.SharedKeys.v23073, maskMove40), (EN.Certificate.SharedKeys.v23417, maskMove41), (EN.Certificate.SharedKeys.v21729, maskMove42), (EN.Certificate.SharedKeys.v22320, maskMove43), (EN.Certificate.SharedKeys.v22320, maskMove44), (EN.Certificate.SharedKeys.v22881, maskMove45), (EN.Certificate.SharedKeys.v22395, maskMove46), (EN.Certificate.SharedKeys.v23073, maskMove47), (EN.Certificate.SharedKeys.v23073, maskMove48), (EN.Certificate.SharedKeys.v23417, maskMove49), (EN.Certificate.SharedKeys.v23570, maskMove50), (EN.Certificate.SharedKeys.v23770, maskMove51), (EN.Certificate.SharedKeys.v23770, maskMove52), (EN.Certificate.SharedKeys.v23952, maskMove53), (EN.Certificate.SharedKeys.v23836, maskMove54), (EN.Certificate.SharedKeys.v24012, maskMove55), (EN.Certificate.SharedKeys.v24012, maskMove56), (EN.Certificate.SharedKeys.v24094, maskMove57)]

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
  replayPatternAt 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-101185) 67108864, #[(⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04623, maskMove58), (EN.Certificate.SharedKeys.v16456, maskMove59), (EN.Certificate.SharedKeys.v16606, maskMove27), (EN.Certificate.SharedKeys.v17761, maskMove60), (EN.Certificate.SharedKeys.v17842, maskMove29), (EN.Certificate.SharedKeys.v17813, maskMove61), (EN.Certificate.SharedKeys.v17889, maskMove31), (EN.Certificate.SharedKeys.v21584, maskMove62), (EN.Certificate.SharedKeys.v21604, maskMove33), (EN.Certificate.SharedKeys.v22265, maskMove63), (EN.Certificate.SharedKeys.v22320, maskMove35), (EN.Certificate.SharedKeys.v22839, maskMove64), (EN.Certificate.SharedKeys.v22881, maskMove37), (EN.Certificate.SharedKeys.v23007, maskMove65), (EN.Certificate.SharedKeys.v23073, maskMove39), (EN.Certificate.SharedKeys.v23366, maskMove66), (EN.Certificate.SharedKeys.v23417, maskMove41), (EN.Certificate.SharedKeys.v22265, maskMove67), (EN.Certificate.SharedKeys.v22320, maskMove43), (EN.Certificate.SharedKeys.v22839, maskMove68), (EN.Certificate.SharedKeys.v22881, maskMove45), (EN.Certificate.SharedKeys.v23007, maskMove69), (EN.Certificate.SharedKeys.v23073, maskMove47), (EN.Certificate.SharedKeys.v23366, maskMove70), (EN.Certificate.SharedKeys.v23417, maskMove49), (EN.Certificate.SharedKeys.v23722, maskMove71), (EN.Certificate.SharedKeys.v23770, maskMove51), (EN.Certificate.SharedKeys.v23928, maskMove72), (EN.Certificate.SharedKeys.v23952, maskMove53), (EN.Certificate.SharedKeys.v23979, maskMove73), (EN.Certificate.SharedKeys.v24012, maskMove55), (EN.Certificate.SharedKeys.v24049, maskMove74), (EN.Certificate.SharedKeys.v24094, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-101185) 67108864, #[(⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-740837) 67108864, #[(⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39411, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04622, maskMove25), (EN.Certificate.SharedKeys.v16484, maskMove75), (EN.Certificate.SharedKeys.v16640, maskMove30), (EN.Certificate.SharedKeys.v17813, maskMove61), (EN.Certificate.SharedKeys.v17889, maskMove31), (EN.Certificate.SharedKeys.v17813, maskMove76), (EN.Certificate.SharedKeys.v17889, maskMove32), (EN.Certificate.SharedKeys.v21584, maskMove62), (EN.Certificate.SharedKeys.v21604, maskMove33), (EN.Certificate.SharedKeys.v22356, maskMove77), (EN.Certificate.SharedKeys.v22395, maskMove38), (EN.Certificate.SharedKeys.v23007, maskMove65), (EN.Certificate.SharedKeys.v23073, maskMove39), (EN.Certificate.SharedKeys.v23007, maskMove78), (EN.Certificate.SharedKeys.v23073, maskMove40), (EN.Certificate.SharedKeys.v23366, maskMove66), (EN.Certificate.SharedKeys.v23417, maskMove41), (EN.Certificate.SharedKeys.v22356, maskMove79), (EN.Certificate.SharedKeys.v22395, maskMove46), (EN.Certificate.SharedKeys.v23007, maskMove69), (EN.Certificate.SharedKeys.v23073, maskMove47), (EN.Certificate.SharedKeys.v23007, maskMove80), (EN.Certificate.SharedKeys.v23073, maskMove48), (EN.Certificate.SharedKeys.v23366, maskMove70), (EN.Certificate.SharedKeys.v23417, maskMove49), (EN.Certificate.SharedKeys.v23802, maskMove81), (EN.Certificate.SharedKeys.v23836, maskMove54), (EN.Certificate.SharedKeys.v23979, maskMove73), (EN.Certificate.SharedKeys.v24012, maskMove55), (EN.Certificate.SharedKeys.v23979, maskMove82), (EN.Certificate.SharedKeys.v24012, maskMove56), (EN.Certificate.SharedKeys.v24049, maskMove74), (EN.Certificate.SharedKeys.v24094, maskMove57)]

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
  replayPatternAt 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-224837) 33554432, #[(⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04621, maskMove83), (EN.Certificate.SharedKeys.v21663, maskMove84), (EN.Certificate.SharedKeys.v21729, maskMove34), (EN.Certificate.SharedKeys.v22265, maskMove63), (EN.Certificate.SharedKeys.v22320, maskMove35), (EN.Certificate.SharedKeys.v22265, maskMove85), (EN.Certificate.SharedKeys.v22320, maskMove36), (EN.Certificate.SharedKeys.v22839, maskMove64), (EN.Certificate.SharedKeys.v22881, maskMove37), (EN.Certificate.SharedKeys.v22356, maskMove77), (EN.Certificate.SharedKeys.v22395, maskMove38), (EN.Certificate.SharedKeys.v23007, maskMove65), (EN.Certificate.SharedKeys.v23073, maskMove39), (EN.Certificate.SharedKeys.v23007, maskMove78), (EN.Certificate.SharedKeys.v23073, maskMove40), (EN.Certificate.SharedKeys.v23366, maskMove66), (EN.Certificate.SharedKeys.v23417, maskMove41), (EN.Certificate.SharedKeys.v23543, maskMove86), (EN.Certificate.SharedKeys.v23570, maskMove50), (EN.Certificate.SharedKeys.v23722, maskMove71), (EN.Certificate.SharedKeys.v23770, maskMove51), (EN.Certificate.SharedKeys.v23722, maskMove87), (EN.Certificate.SharedKeys.v23770, maskMove52), (EN.Certificate.SharedKeys.v23928, maskMove72), (EN.Certificate.SharedKeys.v23952, maskMove53), (EN.Certificate.SharedKeys.v23802, maskMove81), (EN.Certificate.SharedKeys.v23836, maskMove54), (EN.Certificate.SharedKeys.v23979, maskMove73), (EN.Certificate.SharedKeys.v24012, maskMove55), (EN.Certificate.SharedKeys.v23979, maskMove82), (EN.Certificate.SharedKeys.v24012, maskMove56), (EN.Certificate.SharedKeys.v24049, maskMove74), (EN.Certificate.SharedKeys.v24094, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-224837) 33554432, #[(⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-864257) 8388608, #[(⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00543, maskMove88), (EN.Certificate.SharedKeys.v02238, maskMove89), (EN.Certificate.SharedKeys.v02849, maskMove90), (EN.Certificate.SharedKeys.v02891, maskMove91), (EN.Certificate.SharedKeys.v03312, maskMove92), (EN.Certificate.SharedKeys.v03211, maskMove93), (EN.Certificate.SharedKeys.v03550, maskMove94), (EN.Certificate.SharedKeys.v03563, maskMove95), (EN.Certificate.SharedKeys.v03667, maskMove96)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-653723) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00562, maskMove88), (EN.Certificate.SharedKeys.v01467, maskMove97), (EN.Certificate.SharedKeys.v01761, maskMove98), (EN.Certificate.SharedKeys.v02808, maskMove99), (EN.Certificate.SharedKeys.v03288, maskMove100), (EN.Certificate.SharedKeys.v02849, maskMove90), (EN.Certificate.SharedKeys.v03312, maskMove92), (EN.Certificate.SharedKeys.v03550, maskMove94), (EN.Certificate.SharedKeys.v03667, maskMove96)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-23305) 4194304, #[(⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00552, maskMove88), (EN.Certificate.SharedKeys.v01504, maskMove101), (EN.Certificate.SharedKeys.v01761, maskMove98), (EN.Certificate.SharedKeys.v02863, maskMove102), (EN.Certificate.SharedKeys.v03288, maskMove100), (EN.Certificate.SharedKeys.v02891, maskMove91), (EN.Certificate.SharedKeys.v03312, maskMove92), (EN.Certificate.SharedKeys.v03563, maskMove95), (EN.Certificate.SharedKeys.v03667, maskMove96)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-66159) 16777216, #[(⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00546, maskMove88), (EN.Certificate.SharedKeys.v02091, maskMove103), (EN.Certificate.SharedKeys.v02808, maskMove99), (EN.Certificate.SharedKeys.v02863, maskMove102), (EN.Certificate.SharedKeys.v03288, maskMove100), (EN.Certificate.SharedKeys.v03211, maskMove93), (EN.Certificate.SharedKeys.v03550, maskMove94), (EN.Certificate.SharedKeys.v03563, maskMove95), (EN.Certificate.SharedKeys.v03667, maskMove96)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (139503) 33554432, #[(⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02238, maskMove0), (EN.Certificate.SharedKeys.v04630, maskMove25), (EN.Certificate.SharedKeys.v06598, maskMove104), (EN.Certificate.SharedKeys.v06612, maskMove105), (EN.Certificate.SharedKeys.v09047, maskMove106), (EN.Certificate.SharedKeys.v06792, maskMove2), (EN.Certificate.SharedKeys.v09310, maskMove4), (EN.Certificate.SharedKeys.v09337, maskMove6), (EN.Certificate.SharedKeys.v12216, maskMove8), (EN.Certificate.SharedKeys.v12433, maskMove18), (EN.Certificate.SharedKeys.v12611, maskMove20), (EN.Certificate.SharedKeys.v12625, maskMove22), (EN.Certificate.SharedKeys.v13404, maskMove24), (EN.Certificate.SharedKeys.v13023, maskMove10), (EN.Certificate.SharedKeys.v13813, maskMove12), (EN.Certificate.SharedKeys.v13819, maskMove14), (EN.Certificate.SharedKeys.v14312, maskMove16)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (195783) 33554432, #[(⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02237, maskMove0), (EN.Certificate.SharedKeys.v05274, maskMove107), (EN.Certificate.SharedKeys.v06598, maskMove104), (EN.Certificate.SharedKeys.v07489, maskMove108), (EN.Certificate.SharedKeys.v09047, maskMove106), (EN.Certificate.SharedKeys.v08816, maskMove3), (EN.Certificate.SharedKeys.v09310, maskMove4), (EN.Certificate.SharedKeys.v12095, maskMove7), (EN.Certificate.SharedKeys.v12216, maskMove8), (EN.Certificate.SharedKeys.v09823, maskMove19), (EN.Certificate.SharedKeys.v12611, maskMove20), (EN.Certificate.SharedKeys.v10985, maskMove23), (EN.Certificate.SharedKeys.v13404, maskMove24), (EN.Certificate.SharedKeys.v13610, maskMove11), (EN.Certificate.SharedKeys.v13813, maskMove12), (EN.Certificate.SharedKeys.v14036, maskMove15), (EN.Certificate.SharedKeys.v14312, maskMove16)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-42571) 8388608, #[(⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02236, maskMove0), (EN.Certificate.SharedKeys.v05302, maskMove109), (EN.Certificate.SharedKeys.v06612, maskMove105), (EN.Certificate.SharedKeys.v07489, maskMove108), (EN.Certificate.SharedKeys.v09047, maskMove106), (EN.Certificate.SharedKeys.v08858, maskMove5), (EN.Certificate.SharedKeys.v09337, maskMove6), (EN.Certificate.SharedKeys.v12095, maskMove7), (EN.Certificate.SharedKeys.v12216, maskMove8), (EN.Certificate.SharedKeys.v09837, maskMove21), (EN.Certificate.SharedKeys.v12625, maskMove22), (EN.Certificate.SharedKeys.v10985, maskMove23), (EN.Certificate.SharedKeys.v13404, maskMove24), (EN.Certificate.SharedKeys.v13616, maskMove13), (EN.Certificate.SharedKeys.v13819, maskMove14), (EN.Certificate.SharedKeys.v14036, maskMove15), (EN.Certificate.SharedKeys.v14312, maskMove16)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-141183) 67108864, #[(⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02235, maskMove0), (EN.Certificate.SharedKeys.v05862, maskMove1), (EN.Certificate.SharedKeys.v06792, maskMove2), (EN.Certificate.SharedKeys.v08816, maskMove3), (EN.Certificate.SharedKeys.v09310, maskMove4), (EN.Certificate.SharedKeys.v08858, maskMove5), (EN.Certificate.SharedKeys.v09337, maskMove6), (EN.Certificate.SharedKeys.v12095, maskMove7), (EN.Certificate.SharedKeys.v12216, maskMove8), (EN.Certificate.SharedKeys.v12793, maskMove9), (EN.Certificate.SharedKeys.v13023, maskMove10), (EN.Certificate.SharedKeys.v13610, maskMove11), (EN.Certificate.SharedKeys.v13813, maskMove12), (EN.Certificate.SharedKeys.v13616, maskMove13), (EN.Certificate.SharedKeys.v13819, maskMove14), (EN.Certificate.SharedKeys.v14036, maskMove15), (EN.Certificate.SharedKeys.v14312, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows03616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[1, 3, 2, 4, 5, 6, 0], #[6, 0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[1, 3, 2, 4, 5, 6, 0], #[6, 0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2693529) 67108864, #[(⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02234, maskMove0), (EN.Certificate.SharedKeys.v08612, maskMove1), (EN.Certificate.SharedKeys.v12433, maskMove2), (EN.Certificate.SharedKeys.v09823, maskMove3), (EN.Certificate.SharedKeys.v12611, maskMove4), (EN.Certificate.SharedKeys.v09837, maskMove5), (EN.Certificate.SharedKeys.v12625, maskMove6), (EN.Certificate.SharedKeys.v10985, maskMove7), (EN.Certificate.SharedKeys.v13404, maskMove8), (EN.Certificate.SharedKeys.v12793, maskMove9), (EN.Certificate.SharedKeys.v13023, maskMove10), (EN.Certificate.SharedKeys.v13610, maskMove11), (EN.Certificate.SharedKeys.v13813, maskMove12), (EN.Certificate.SharedKeys.v13616, maskMove13), (EN.Certificate.SharedKeys.v13819, maskMove14), (EN.Certificate.SharedKeys.v14036, maskMove15), (EN.Certificate.SharedKeys.v14312, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-679053) 33554432, #[(⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04630, maskMove17), (EN.Certificate.SharedKeys.v16163, maskMove18), (EN.Certificate.SharedKeys.v16607, maskMove19), (EN.Certificate.SharedKeys.v16609, maskMove20), (EN.Certificate.SharedKeys.v17844, maskMove21), (EN.Certificate.SharedKeys.v16637, maskMove22), (EN.Certificate.SharedKeys.v17887, maskMove23), (EN.Certificate.SharedKeys.v17891, maskMove24), (EN.Certificate.SharedKeys.v21606, maskMove25), (EN.Certificate.SharedKeys.v21730, maskMove26), (EN.Certificate.SharedKeys.v22321, maskMove27), (EN.Certificate.SharedKeys.v22322, maskMove28), (EN.Certificate.SharedKeys.v22882, maskMove29), (EN.Certificate.SharedKeys.v22394, maskMove30), (EN.Certificate.SharedKeys.v23071, maskMove31), (EN.Certificate.SharedKeys.v23074, maskMove32), (EN.Certificate.SharedKeys.v23418, maskMove33), (EN.Certificate.SharedKeys.v21730, maskMove34), (EN.Certificate.SharedKeys.v22321, maskMove35), (EN.Certificate.SharedKeys.v22322, maskMove36), (EN.Certificate.SharedKeys.v22882, maskMove37), (EN.Certificate.SharedKeys.v22394, maskMove38), (EN.Certificate.SharedKeys.v23071, maskMove39), (EN.Certificate.SharedKeys.v23074, maskMove40), (EN.Certificate.SharedKeys.v23418, maskMove41), (EN.Certificate.SharedKeys.v23571, maskMove42), (EN.Certificate.SharedKeys.v23771, maskMove43), (EN.Certificate.SharedKeys.v23772, maskMove44), (EN.Certificate.SharedKeys.v23953, maskMove45), (EN.Certificate.SharedKeys.v23835, maskMove46), (EN.Certificate.SharedKeys.v24013, maskMove47), (EN.Certificate.SharedKeys.v24014, maskMove48), (EN.Certificate.SharedKeys.v24095, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-837945) 67108864, #[(⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04629, maskMove17), (EN.Certificate.SharedKeys.v16457, maskMove50), (EN.Certificate.SharedKeys.v16607, maskMove19), (EN.Certificate.SharedKeys.v17762, maskMove51), (EN.Certificate.SharedKeys.v17844, maskMove21), (EN.Certificate.SharedKeys.v17809, maskMove52), (EN.Certificate.SharedKeys.v17887, maskMove23), (EN.Certificate.SharedKeys.v21585, maskMove53), (EN.Certificate.SharedKeys.v21606, maskMove25), (EN.Certificate.SharedKeys.v22266, maskMove54), (EN.Certificate.SharedKeys.v22321, maskMove27), (EN.Certificate.SharedKeys.v22840, maskMove55), (EN.Certificate.SharedKeys.v22882, maskMove29), (EN.Certificate.SharedKeys.v23005, maskMove56), (EN.Certificate.SharedKeys.v23071, maskMove31), (EN.Certificate.SharedKeys.v23367, maskMove57), (EN.Certificate.SharedKeys.v23418, maskMove33), (EN.Certificate.SharedKeys.v22266, maskMove58), (EN.Certificate.SharedKeys.v22321, maskMove35), (EN.Certificate.SharedKeys.v22840, maskMove59), (EN.Certificate.SharedKeys.v22882, maskMove37), (EN.Certificate.SharedKeys.v23005, maskMove60), (EN.Certificate.SharedKeys.v23071, maskMove39), (EN.Certificate.SharedKeys.v23367, maskMove61), (EN.Certificate.SharedKeys.v23418, maskMove41), (EN.Certificate.SharedKeys.v23723, maskMove62), (EN.Certificate.SharedKeys.v23771, maskMove43), (EN.Certificate.SharedKeys.v23929, maskMove63), (EN.Certificate.SharedKeys.v23953, maskMove45), (EN.Certificate.SharedKeys.v23980, maskMove64), (EN.Certificate.SharedKeys.v24013, maskMove47), (EN.Certificate.SharedKeys.v24050, maskMove65), (EN.Certificate.SharedKeys.v24095, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (9011) 4194304, #[(⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04628, maskMove17), (EN.Certificate.SharedKeys.v16459, maskMove66), (EN.Certificate.SharedKeys.v16609, maskMove20), (EN.Certificate.SharedKeys.v17762, maskMove51), (EN.Certificate.SharedKeys.v17844, maskMove21), (EN.Certificate.SharedKeys.v17815, maskMove67), (EN.Certificate.SharedKeys.v17891, maskMove24), (EN.Certificate.SharedKeys.v21585, maskMove53), (EN.Certificate.SharedKeys.v21606, maskMove25), (EN.Certificate.SharedKeys.v22267, maskMove68), (EN.Certificate.SharedKeys.v22322, maskMove28), (EN.Certificate.SharedKeys.v22840, maskMove55), (EN.Certificate.SharedKeys.v22882, maskMove29), (EN.Certificate.SharedKeys.v23008, maskMove69), (EN.Certificate.SharedKeys.v23074, maskMove32), (EN.Certificate.SharedKeys.v23367, maskMove57), (EN.Certificate.SharedKeys.v23418, maskMove33), (EN.Certificate.SharedKeys.v22267, maskMove70), (EN.Certificate.SharedKeys.v22322, maskMove36), (EN.Certificate.SharedKeys.v22840, maskMove59), (EN.Certificate.SharedKeys.v22882, maskMove37), (EN.Certificate.SharedKeys.v23008, maskMove71), (EN.Certificate.SharedKeys.v23074, maskMove40), (EN.Certificate.SharedKeys.v23367, maskMove61), (EN.Certificate.SharedKeys.v23418, maskMove41), (EN.Certificate.SharedKeys.v23724, maskMove72), (EN.Certificate.SharedKeys.v23772, maskMove44), (EN.Certificate.SharedKeys.v23929, maskMove63), (EN.Certificate.SharedKeys.v23953, maskMove45), (EN.Certificate.SharedKeys.v23981, maskMove73), (EN.Certificate.SharedKeys.v24014, maskMove48), (EN.Certificate.SharedKeys.v24050, maskMove65), (EN.Certificate.SharedKeys.v24095, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (679795) 67108864, #[(⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04627, maskMove17), (EN.Certificate.SharedKeys.v16481, maskMove74), (EN.Certificate.SharedKeys.v16637, maskMove22), (EN.Certificate.SharedKeys.v17809, maskMove52), (EN.Certificate.SharedKeys.v17887, maskMove23), (EN.Certificate.SharedKeys.v17815, maskMove67), (EN.Certificate.SharedKeys.v17891, maskMove24), (EN.Certificate.SharedKeys.v21585, maskMove53), (EN.Certificate.SharedKeys.v21606, maskMove25), (EN.Certificate.SharedKeys.v22355, maskMove75), (EN.Certificate.SharedKeys.v22394, maskMove30), (EN.Certificate.SharedKeys.v23005, maskMove56), (EN.Certificate.SharedKeys.v23071, maskMove31), (EN.Certificate.SharedKeys.v23008, maskMove69), (EN.Certificate.SharedKeys.v23074, maskMove32), (EN.Certificate.SharedKeys.v23367, maskMove57), (EN.Certificate.SharedKeys.v23418, maskMove33), (EN.Certificate.SharedKeys.v22355, maskMove76), (EN.Certificate.SharedKeys.v22394, maskMove38), (EN.Certificate.SharedKeys.v23005, maskMove60), (EN.Certificate.SharedKeys.v23071, maskMove39), (EN.Certificate.SharedKeys.v23008, maskMove71), (EN.Certificate.SharedKeys.v23074, maskMove40), (EN.Certificate.SharedKeys.v23367, maskMove61), (EN.Certificate.SharedKeys.v23418, maskMove41), (EN.Certificate.SharedKeys.v23801, maskMove77), (EN.Certificate.SharedKeys.v23835, maskMove46), (EN.Certificate.SharedKeys.v23980, maskMove64), (EN.Certificate.SharedKeys.v24013, maskMove47), (EN.Certificate.SharedKeys.v23981, maskMove73), (EN.Certificate.SharedKeys.v24014, maskMove48), (EN.Certificate.SharedKeys.v24050, maskMove65), (EN.Certificate.SharedKeys.v24095, maskMove49)]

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
  replayPatternAt 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1027781) 33554432, #[(⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04626, maskMove78), (EN.Certificate.SharedKeys.v21664, maskMove79), (EN.Certificate.SharedKeys.v21730, maskMove26), (EN.Certificate.SharedKeys.v22266, maskMove54), (EN.Certificate.SharedKeys.v22321, maskMove27), (EN.Certificate.SharedKeys.v22267, maskMove68), (EN.Certificate.SharedKeys.v22322, maskMove28), (EN.Certificate.SharedKeys.v22840, maskMove55), (EN.Certificate.SharedKeys.v22882, maskMove29), (EN.Certificate.SharedKeys.v22355, maskMove75), (EN.Certificate.SharedKeys.v22394, maskMove30), (EN.Certificate.SharedKeys.v23005, maskMove56), (EN.Certificate.SharedKeys.v23071, maskMove31), (EN.Certificate.SharedKeys.v23008, maskMove69), (EN.Certificate.SharedKeys.v23074, maskMove32), (EN.Certificate.SharedKeys.v23367, maskMove57), (EN.Certificate.SharedKeys.v23418, maskMove33), (EN.Certificate.SharedKeys.v23544, maskMove80), (EN.Certificate.SharedKeys.v23571, maskMove42), (EN.Certificate.SharedKeys.v23723, maskMove62), (EN.Certificate.SharedKeys.v23771, maskMove43), (EN.Certificate.SharedKeys.v23724, maskMove72), (EN.Certificate.SharedKeys.v23772, maskMove44), (EN.Certificate.SharedKeys.v23929, maskMove63), (EN.Certificate.SharedKeys.v23953, maskMove45), (EN.Certificate.SharedKeys.v23801, maskMove77), (EN.Certificate.SharedKeys.v23835, maskMove46), (EN.Certificate.SharedKeys.v23980, maskMove64), (EN.Certificate.SharedKeys.v24013, maskMove47), (EN.Certificate.SharedKeys.v23981, maskMove73), (EN.Certificate.SharedKeys.v24014, maskMove48), (EN.Certificate.SharedKeys.v24050, maskMove65), (EN.Certificate.SharedKeys.v24095, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1027781) 33554432, #[(⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1800057) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00578, maskMove81), (EN.Certificate.SharedKeys.v02259, maskMove82), (EN.Certificate.SharedKeys.v02938, maskMove83), (EN.Certificate.SharedKeys.v03064, maskMove84), (EN.Certificate.SharedKeys.v03469, maskMove85), (EN.Certificate.SharedKeys.v03103, maskMove86), (EN.Certificate.SharedKeys.v03526, maskMove87), (EN.Certificate.SharedKeys.v03605, maskMove88), (EN.Certificate.SharedKeys.v03704, maskMove89)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (407467) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00597, maskMove81), (EN.Certificate.SharedKeys.v01525, maskMove90), (EN.Certificate.SharedKeys.v01777, maskMove91), (EN.Certificate.SharedKeys.v02790, maskMove92), (EN.Certificate.SharedKeys.v03337, maskMove93), (EN.Certificate.SharedKeys.v02938, maskMove83), (EN.Certificate.SharedKeys.v03469, maskMove85), (EN.Certificate.SharedKeys.v03526, maskMove87), (EN.Certificate.SharedKeys.v03704, maskMove89)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1597245) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00587, maskMove81), (EN.Certificate.SharedKeys.v01662, maskMove94), (EN.Certificate.SharedKeys.v01777, maskMove91), (EN.Certificate.SharedKeys.v03023, maskMove95), (EN.Certificate.SharedKeys.v03337, maskMove93), (EN.Certificate.SharedKeys.v03064, maskMove84), (EN.Certificate.SharedKeys.v03469, maskMove85), (EN.Certificate.SharedKeys.v03605, maskMove88), (EN.Certificate.SharedKeys.v03704, maskMove89)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-478097) 16777216, #[(⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00581, maskMove81), (EN.Certificate.SharedKeys.v02033, maskMove96), (EN.Certificate.SharedKeys.v02790, maskMove92), (EN.Certificate.SharedKeys.v03023, maskMove95), (EN.Certificate.SharedKeys.v03337, maskMove93), (EN.Certificate.SharedKeys.v03103, maskMove86), (EN.Certificate.SharedKeys.v03526, maskMove87), (EN.Certificate.SharedKeys.v03605, maskMove88), (EN.Certificate.SharedKeys.v03704, maskMove89)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-77193) 16777216, #[(⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02259, maskMove0), (EN.Certificate.SharedKeys.v04636, maskMove17), (EN.Certificate.SharedKeys.v06619, maskMove97), (EN.Certificate.SharedKeys.v06654, maskMove98), (EN.Certificate.SharedKeys.v09081, maskMove99), (EN.Certificate.SharedKeys.v06772, maskMove100), (EN.Certificate.SharedKeys.v09303, maskMove101), (EN.Certificate.SharedKeys.v09351, maskMove102), (EN.Certificate.SharedKeys.v12228, maskMove103), (EN.Certificate.SharedKeys.v12439, maskMove2), (EN.Certificate.SharedKeys.v12714, maskMove4), (EN.Certificate.SharedKeys.v12739, maskMove6), (EN.Certificate.SharedKeys.v13446, maskMove8), (EN.Certificate.SharedKeys.v13010, maskMove10), (EN.Certificate.SharedKeys.v13808, maskMove104), (EN.Certificate.SharedKeys.v13825, maskMove14), (EN.Certificate.SharedKeys.v14319, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-786269) 67108864, #[(⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02258, maskMove0), (EN.Certificate.SharedKeys.v05309, maskMove105), (EN.Certificate.SharedKeys.v06619, maskMove97), (EN.Certificate.SharedKeys.v07532, maskMove106), (EN.Certificate.SharedKeys.v09081, maskMove99), (EN.Certificate.SharedKeys.v08809, maskMove107), (EN.Certificate.SharedKeys.v09303, maskMove101), (EN.Certificate.SharedKeys.v12107, maskMove108), (EN.Certificate.SharedKeys.v12228, maskMove103), (EN.Certificate.SharedKeys.v09949, maskMove3), (EN.Certificate.SharedKeys.v12714, maskMove4), (EN.Certificate.SharedKeys.v11049, maskMove7), (EN.Certificate.SharedKeys.v13446, maskMove8), (EN.Certificate.SharedKeys.v13605, maskMove109), (EN.Certificate.SharedKeys.v13808, maskMove104), (EN.Certificate.SharedKeys.v14043, maskMove15), (EN.Certificate.SharedKeys.v14319, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (23543) 4194304, #[(⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02257, maskMove0), (EN.Certificate.SharedKeys.v05407, maskMove110), (EN.Certificate.SharedKeys.v06654, maskMove98), (EN.Certificate.SharedKeys.v07532, maskMove106), (EN.Certificate.SharedKeys.v09081, maskMove99), (EN.Certificate.SharedKeys.v08893, maskMove111), (EN.Certificate.SharedKeys.v09351, maskMove102), (EN.Certificate.SharedKeys.v12107, maskMove108), (EN.Certificate.SharedKeys.v12228, maskMove103), (EN.Certificate.SharedKeys.v10012, maskMove5), (EN.Certificate.SharedKeys.v12739, maskMove6), (EN.Certificate.SharedKeys.v11049, maskMove7), (EN.Certificate.SharedKeys.v13446, maskMove8), (EN.Certificate.SharedKeys.v13622, maskMove13), (EN.Certificate.SharedKeys.v13825, maskMove14), (EN.Certificate.SharedKeys.v14043, maskMove15), (EN.Certificate.SharedKeys.v14319, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (532565) 16777216, #[(⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02256, maskMove0), (EN.Certificate.SharedKeys.v05826, maskMove112), (EN.Certificate.SharedKeys.v06772, maskMove100), (EN.Certificate.SharedKeys.v08809, maskMove107), (EN.Certificate.SharedKeys.v09303, maskMove101), (EN.Certificate.SharedKeys.v08893, maskMove111), (EN.Certificate.SharedKeys.v09351, maskMove102), (EN.Certificate.SharedKeys.v12107, maskMove108), (EN.Certificate.SharedKeys.v12228, maskMove103), (EN.Certificate.SharedKeys.v12750, maskMove9), (EN.Certificate.SharedKeys.v13010, maskMove10), (EN.Certificate.SharedKeys.v13605, maskMove109), (EN.Certificate.SharedKeys.v13808, maskMove104), (EN.Certificate.SharedKeys.v13622, maskMove13), (EN.Certificate.SharedKeys.v13825, maskMove14), (EN.Certificate.SharedKeys.v14043, maskMove15), (EN.Certificate.SharedKeys.v14319, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-686255) 33554432, #[(⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02255, maskMove0), (EN.Certificate.SharedKeys.v08646, maskMove1), (EN.Certificate.SharedKeys.v12439, maskMove2), (EN.Certificate.SharedKeys.v09949, maskMove3), (EN.Certificate.SharedKeys.v12714, maskMove4), (EN.Certificate.SharedKeys.v10012, maskMove5), (EN.Certificate.SharedKeys.v12739, maskMove6), (EN.Certificate.SharedKeys.v11049, maskMove7), (EN.Certificate.SharedKeys.v13446, maskMove8), (EN.Certificate.SharedKeys.v12750, maskMove9), (EN.Certificate.SharedKeys.v13010, maskMove10), (EN.Certificate.SharedKeys.v13605, maskMove109), (EN.Certificate.SharedKeys.v13808, maskMove104), (EN.Certificate.SharedKeys.v13622, maskMove13), (EN.Certificate.SharedKeys.v13825, maskMove14), (EN.Certificate.SharedKeys.v14043, maskMove15), (EN.Certificate.SharedKeys.v14319, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03632
end
