module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P029
public import ENReplay.Keys.P031
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P010
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2014
  destination := 1022
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 2046
  destination := 2046
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18398
  destination := 3966
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 18430
  destination := 4094
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133086
  destination := 3966
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 133118
  destination := 4094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149470
  destination := 8126
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 149502
  destination := 8190
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 526334
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 542686
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 542718
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657374
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673790
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050590
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1050622
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1066974
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1067006
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1181662
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1181694
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198046
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1198078
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1574910
  destination := 8190
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591262
  destination := 16318
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1591294
  destination := 16382
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1705950
  destination := 16318
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1722366
  destination := 32703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 17374
  destination := 3962
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 17406
  destination := 3966
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 148446
  destination := 8124
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 148478
  destination := 8126
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 541662
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 541694
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 672734
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 672766
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1065950
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1065982
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1197022
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1197054
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1590238
  destination := 16316
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1590270
  destination := 16318
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1721310
  destination := 32700
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1721342
  destination := 32701
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 525278
  destination := 3962
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 525310
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 656382
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1573854
  destination := 8124
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1573886
  destination := 8126
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1704958
  destination := 16318
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1022
  destination := 1022
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 132094
  destination := 3966
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1049598
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1180670
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 132062
  destination := 3962
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1180638
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133118
  destination := 4094
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1181694
  destination := 8190
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 149470
  destination := 8126
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1198046
  destination := 16318
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 4, 3, 5, 6, 1], #[1, 6, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 5, 4, 2, 6, 3], #[1, 0, 4, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-555899599536561643816638615900859657) 6928187166872959493434445777785061376, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04456, maskMove0), (EN.Certificate.SharedKeys.v16116, maskMove1), (EN.Certificate.SharedKeys.v16131, maskMove2), (EN.Certificate.SharedKeys.v17586, maskMove3), (EN.Certificate.SharedKeys.v17625, maskMove4), (EN.Certificate.SharedKeys.v17586, maskMove5), (EN.Certificate.SharedKeys.v17625, maskMove6), (EN.Certificate.SharedKeys.v20711, maskMove7), (EN.Certificate.SharedKeys.v20765, maskMove8), (EN.Certificate.SharedKeys.v17589, maskMove9), (EN.Certificate.SharedKeys.v17631, maskMove10), (EN.Certificate.SharedKeys.v20712, maskMove11), (EN.Certificate.SharedKeys.v20766, maskMove12), (EN.Certificate.SharedKeys.v20712, maskMove13), (EN.Certificate.SharedKeys.v20766, maskMove14), (EN.Certificate.SharedKeys.v21435, maskMove15), (EN.Certificate.SharedKeys.v21485, maskMove16), (EN.Certificate.SharedKeys.v17589, maskMove17), (EN.Certificate.SharedKeys.v17631, maskMove18), (EN.Certificate.SharedKeys.v20712, maskMove19), (EN.Certificate.SharedKeys.v20766, maskMove20), (EN.Certificate.SharedKeys.v20712, maskMove21), (EN.Certificate.SharedKeys.v20766, maskMove22), (EN.Certificate.SharedKeys.v21435, maskMove23), (EN.Certificate.SharedKeys.v21485, maskMove24), (EN.Certificate.SharedKeys.v20716, maskMove25), (EN.Certificate.SharedKeys.v20773, maskMove26), (EN.Certificate.SharedKeys.v21436, maskMove27), (EN.Certificate.SharedKeys.v21486, maskMove28), (EN.Certificate.SharedKeys.v21436, maskMove29), (EN.Certificate.SharedKeys.v21486, maskMove30), (EN.Certificate.SharedKeys.v21536, maskMove31), (EN.Certificate.SharedKeys.v21547, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-18958460923526141126419629203748685) 1732046791718239873358611444446265344, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04455, maskMove33), (EN.Certificate.SharedKeys.v17517, maskMove34), (EN.Certificate.SharedKeys.v17570, maskMove35), (EN.Certificate.SharedKeys.v17586, maskMove3), (EN.Certificate.SharedKeys.v17625, maskMove4), (EN.Certificate.SharedKeys.v20657, maskMove36), (EN.Certificate.SharedKeys.v20697, maskMove37), (EN.Certificate.SharedKeys.v20711, maskMove7), (EN.Certificate.SharedKeys.v20765, maskMove8), (EN.Certificate.SharedKeys.v20658, maskMove38), (EN.Certificate.SharedKeys.v20698, maskMove39), (EN.Certificate.SharedKeys.v20712, maskMove11), (EN.Certificate.SharedKeys.v20766, maskMove12), (EN.Certificate.SharedKeys.v21387, maskMove40), (EN.Certificate.SharedKeys.v21423, maskMove41), (EN.Certificate.SharedKeys.v21435, maskMove15), (EN.Certificate.SharedKeys.v21485, maskMove16), (EN.Certificate.SharedKeys.v20658, maskMove42), (EN.Certificate.SharedKeys.v20698, maskMove43), (EN.Certificate.SharedKeys.v20712, maskMove19), (EN.Certificate.SharedKeys.v20766, maskMove20), (EN.Certificate.SharedKeys.v21387, maskMove44), (EN.Certificate.SharedKeys.v21423, maskMove45), (EN.Certificate.SharedKeys.v21435, maskMove23), (EN.Certificate.SharedKeys.v21485, maskMove24), (EN.Certificate.SharedKeys.v21388, maskMove46), (EN.Certificate.SharedKeys.v21424, maskMove47), (EN.Certificate.SharedKeys.v21436, maskMove27), (EN.Certificate.SharedKeys.v21486, maskMove28), (EN.Certificate.SharedKeys.v21523, maskMove48), (EN.Certificate.SharedKeys.v21530, maskMove49), (EN.Certificate.SharedKeys.v21536, maskMove31), (EN.Certificate.SharedKeys.v21547, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-91819) 8388608, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-274017966174042606519759083116508203) 3464093583436479746717222888892530688, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04454, maskMove50), (EN.Certificate.SharedKeys.v17522, maskMove51), (EN.Certificate.SharedKeys.v17580, maskMove52), (EN.Certificate.SharedKeys.v17589, maskMove9), (EN.Certificate.SharedKeys.v17631, maskMove10), (EN.Certificate.SharedKeys.v20658, maskMove38), (EN.Certificate.SharedKeys.v20698, maskMove39), (EN.Certificate.SharedKeys.v20712, maskMove11), (EN.Certificate.SharedKeys.v20766, maskMove12), (EN.Certificate.SharedKeys.v20658, maskMove53), (EN.Certificate.SharedKeys.v20698, maskMove54), (EN.Certificate.SharedKeys.v20712, maskMove13), (EN.Certificate.SharedKeys.v20766, maskMove14), (EN.Certificate.SharedKeys.v21387, maskMove40), (EN.Certificate.SharedKeys.v21423, maskMove41), (EN.Certificate.SharedKeys.v21435, maskMove15), (EN.Certificate.SharedKeys.v21485, maskMove16), (EN.Certificate.SharedKeys.v20665, maskMove55), (EN.Certificate.SharedKeys.v20705, maskMove56), (EN.Certificate.SharedKeys.v20716, maskMove25), (EN.Certificate.SharedKeys.v20773, maskMove26), (EN.Certificate.SharedKeys.v21388, maskMove46), (EN.Certificate.SharedKeys.v21424, maskMove47), (EN.Certificate.SharedKeys.v21436, maskMove27), (EN.Certificate.SharedKeys.v21486, maskMove28), (EN.Certificate.SharedKeys.v21388, maskMove57), (EN.Certificate.SharedKeys.v21424, maskMove58), (EN.Certificate.SharedKeys.v21436, maskMove29), (EN.Certificate.SharedKeys.v21486, maskMove30), (EN.Certificate.SharedKeys.v21523, maskMove48), (EN.Certificate.SharedKeys.v21530, maskMove49), (EN.Certificate.SharedKeys.v21536, maskMove31), (EN.Certificate.SharedKeys.v21547, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5308469) 67108864, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-230507950761100411543398880161) 20282409603651670423947251286016, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04461, maskMove59), (EN.Certificate.SharedKeys.v16111, maskMove60), (EN.Certificate.SharedKeys.v16132, maskMove2), (EN.Certificate.SharedKeys.v17571, maskMove35), (EN.Certificate.SharedKeys.v17626, maskMove4), (EN.Certificate.SharedKeys.v17582, maskMove61), (EN.Certificate.SharedKeys.v17632, maskMove6), (EN.Certificate.SharedKeys.v20699, maskMove37), (EN.Certificate.SharedKeys.v20767, maskMove8), (EN.Certificate.SharedKeys.v17582, maskMove52), (EN.Certificate.SharedKeys.v17632, maskMove10), (EN.Certificate.SharedKeys.v20699, maskMove39), (EN.Certificate.SharedKeys.v20767, maskMove12), (EN.Certificate.SharedKeys.v20707, maskMove54), (EN.Certificate.SharedKeys.v20774, maskMove14), (EN.Certificate.SharedKeys.v21425, maskMove41), (EN.Certificate.SharedKeys.v21487, maskMove16), (EN.Certificate.SharedKeys.v17582, maskMove62), (EN.Certificate.SharedKeys.v17632, maskMove18), (EN.Certificate.SharedKeys.v20699, maskMove43), (EN.Certificate.SharedKeys.v20767, maskMove20), (EN.Certificate.SharedKeys.v20707, maskMove63), (EN.Certificate.SharedKeys.v20774, maskMove22), (EN.Certificate.SharedKeys.v21425, maskMove45), (EN.Certificate.SharedKeys.v21487, maskMove24), (EN.Certificate.SharedKeys.v20707, maskMove56), (EN.Certificate.SharedKeys.v20774, maskMove26), (EN.Certificate.SharedKeys.v21425, maskMove47), (EN.Certificate.SharedKeys.v21487, maskMove28), (EN.Certificate.SharedKeys.v21432, maskMove58), (EN.Certificate.SharedKeys.v21493, maskMove30), (EN.Certificate.SharedKeys.v21533, maskMove49), (EN.Certificate.SharedKeys.v21548, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-762687) 67108864, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-69799196282976762849171300572591117) 6928187166872959493434445777785061376, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04460, maskMove0), (EN.Certificate.SharedKeys.v17518, maskMove34), (EN.Certificate.SharedKeys.v17571, maskMove35), (EN.Certificate.SharedKeys.v17571, maskMove3), (EN.Certificate.SharedKeys.v17626, maskMove4), (EN.Certificate.SharedKeys.v20659, maskMove36), (EN.Certificate.SharedKeys.v20699, maskMove37), (EN.Certificate.SharedKeys.v20699, maskMove7), (EN.Certificate.SharedKeys.v20767, maskMove8), (EN.Certificate.SharedKeys.v20659, maskMove38), (EN.Certificate.SharedKeys.v20699, maskMove39), (EN.Certificate.SharedKeys.v20699, maskMove11), (EN.Certificate.SharedKeys.v20767, maskMove12), (EN.Certificate.SharedKeys.v21389, maskMove40), (EN.Certificate.SharedKeys.v21425, maskMove41), (EN.Certificate.SharedKeys.v21425, maskMove15), (EN.Certificate.SharedKeys.v21487, maskMove16), (EN.Certificate.SharedKeys.v20659, maskMove42), (EN.Certificate.SharedKeys.v20699, maskMove43), (EN.Certificate.SharedKeys.v20699, maskMove19), (EN.Certificate.SharedKeys.v20767, maskMove20), (EN.Certificate.SharedKeys.v21389, maskMove44), (EN.Certificate.SharedKeys.v21425, maskMove45), (EN.Certificate.SharedKeys.v21425, maskMove23), (EN.Certificate.SharedKeys.v21487, maskMove24), (EN.Certificate.SharedKeys.v21389, maskMove46), (EN.Certificate.SharedKeys.v21425, maskMove47), (EN.Certificate.SharedKeys.v21425, maskMove27), (EN.Certificate.SharedKeys.v21487, maskMove28), (EN.Certificate.SharedKeys.v21524, maskMove48), (EN.Certificate.SharedKeys.v21533, maskMove49), (EN.Certificate.SharedKeys.v21533, maskMove31), (EN.Certificate.SharedKeys.v21548, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-9058504521038059972818889712375579) 659827349225996142231851978836672512, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04459, maskMove64), (EN.Certificate.SharedKeys.v17523, maskMove65), (EN.Certificate.SharedKeys.v17582, maskMove61), (EN.Certificate.SharedKeys.v17582, maskMove5), (EN.Certificate.SharedKeys.v17632, maskMove6), (EN.Certificate.SharedKeys.v20659, maskMove36), (EN.Certificate.SharedKeys.v20699, maskMove37), (EN.Certificate.SharedKeys.v20699, maskMove7), (EN.Certificate.SharedKeys.v20767, maskMove8), (EN.Certificate.SharedKeys.v20666, maskMove53), (EN.Certificate.SharedKeys.v20707, maskMove54), (EN.Certificate.SharedKeys.v20707, maskMove13), (EN.Certificate.SharedKeys.v20774, maskMove14), (EN.Certificate.SharedKeys.v21389, maskMove40), (EN.Certificate.SharedKeys.v21425, maskMove41), (EN.Certificate.SharedKeys.v21425, maskMove15), (EN.Certificate.SharedKeys.v21487, maskMove16), (EN.Certificate.SharedKeys.v20666, maskMove66), (EN.Certificate.SharedKeys.v20707, maskMove63), (EN.Certificate.SharedKeys.v20707, maskMove21), (EN.Certificate.SharedKeys.v20774, maskMove22), (EN.Certificate.SharedKeys.v21389, maskMove44), (EN.Certificate.SharedKeys.v21425, maskMove45), (EN.Certificate.SharedKeys.v21425, maskMove23), (EN.Certificate.SharedKeys.v21487, maskMove24), (EN.Certificate.SharedKeys.v21395, maskMove57), (EN.Certificate.SharedKeys.v21432, maskMove58), (EN.Certificate.SharedKeys.v21432, maskMove29), (EN.Certificate.SharedKeys.v21493, maskMove30), (EN.Certificate.SharedKeys.v21524, maskMove48), (EN.Certificate.SharedKeys.v21533, maskMove49), (EN.Certificate.SharedKeys.v21533, maskMove31), (EN.Certificate.SharedKeys.v21548, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-921309) 67108864, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (-921309) 67108864, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (487238171330262858640171784793) 20282409603651670423947251286016, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04465, maskMove67), (EN.Certificate.SharedKeys.v16112, maskMove60), (EN.Certificate.SharedKeys.v16133, maskMove2), (EN.Certificate.SharedKeys.v17572, maskMove35), (EN.Certificate.SharedKeys.v17628, maskMove4), (EN.Certificate.SharedKeys.v17581, maskMove61), (EN.Certificate.SharedKeys.v17628, maskMove68), (EN.Certificate.SharedKeys.v20700, maskMove37), (EN.Certificate.SharedKeys.v20768, maskMove8), (EN.Certificate.SharedKeys.v17583, maskMove52), (EN.Certificate.SharedKeys.v17633, maskMove10), (EN.Certificate.SharedKeys.v20701, maskMove39), (EN.Certificate.SharedKeys.v20769, maskMove12), (EN.Certificate.SharedKeys.v20706, maskMove54), (EN.Certificate.SharedKeys.v20769, maskMove69), (EN.Certificate.SharedKeys.v21426, maskMove41), (EN.Certificate.SharedKeys.v21488, maskMove16), (EN.Certificate.SharedKeys.v17583, maskMove62), (EN.Certificate.SharedKeys.v17633, maskMove18), (EN.Certificate.SharedKeys.v20701, maskMove43), (EN.Certificate.SharedKeys.v20769, maskMove20), (EN.Certificate.SharedKeys.v20706, maskMove63), (EN.Certificate.SharedKeys.v20769, maskMove70), (EN.Certificate.SharedKeys.v21426, maskMove45), (EN.Certificate.SharedKeys.v21488, maskMove24), (EN.Certificate.SharedKeys.v20708, maskMove56), (EN.Certificate.SharedKeys.v20775, maskMove26), (EN.Certificate.SharedKeys.v21427, maskMove47), (EN.Certificate.SharedKeys.v21489, maskMove28), (EN.Certificate.SharedKeys.v21431, maskMove58), (EN.Certificate.SharedKeys.v21489, maskMove71), (EN.Certificate.SharedKeys.v21534, maskMove49), (EN.Certificate.SharedKeys.v21549, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1612135) 67108864, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04465, maskMove67), (EN.Certificate.SharedKeys.v16112, maskMove60), (EN.Certificate.SharedKeys.v16133, maskMove2), (EN.Certificate.SharedKeys.v17572, maskMove35), (EN.Certificate.SharedKeys.v17628, maskMove4), (EN.Certificate.SharedKeys.v17581, maskMove61), (EN.Certificate.SharedKeys.v17628, maskMove68), (EN.Certificate.SharedKeys.v20700, maskMove37), (EN.Certificate.SharedKeys.v20768, maskMove8), (EN.Certificate.SharedKeys.v17583, maskMove52), (EN.Certificate.SharedKeys.v17633, maskMove10), (EN.Certificate.SharedKeys.v20701, maskMove39), (EN.Certificate.SharedKeys.v20769, maskMove12), (EN.Certificate.SharedKeys.v20706, maskMove54), (EN.Certificate.SharedKeys.v20769, maskMove69), (EN.Certificate.SharedKeys.v21426, maskMove41), (EN.Certificate.SharedKeys.v21488, maskMove16), (EN.Certificate.SharedKeys.v17583, maskMove62), (EN.Certificate.SharedKeys.v17633, maskMove18), (EN.Certificate.SharedKeys.v20701, maskMove43), (EN.Certificate.SharedKeys.v20769, maskMove20), (EN.Certificate.SharedKeys.v20706, maskMove63), (EN.Certificate.SharedKeys.v20769, maskMove70), (EN.Certificate.SharedKeys.v21426, maskMove45), (EN.Certificate.SharedKeys.v21488, maskMove24), (EN.Certificate.SharedKeys.v20708, maskMove56), (EN.Certificate.SharedKeys.v20775, maskMove26), (EN.Certificate.SharedKeys.v21427, maskMove47), (EN.Certificate.SharedKeys.v21489, maskMove28), (EN.Certificate.SharedKeys.v21431, maskMove58), (EN.Certificate.SharedKeys.v21489, maskMove71), (EN.Certificate.SharedKeys.v21534, maskMove49), (EN.Certificate.SharedKeys.v21549, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-67004648451298288956245770877) 2535301200456458802993406410752, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04464, maskMove67), (EN.Certificate.SharedKeys.v17519, maskMove34), (EN.Certificate.SharedKeys.v17572, maskMove35), (EN.Certificate.SharedKeys.v17581, maskMove3), (EN.Certificate.SharedKeys.v17628, maskMove4), (EN.Certificate.SharedKeys.v20660, maskMove36), (EN.Certificate.SharedKeys.v20700, maskMove37), (EN.Certificate.SharedKeys.v20700, maskMove72), (EN.Certificate.SharedKeys.v20768, maskMove8), (EN.Certificate.SharedKeys.v20661, maskMove38), (EN.Certificate.SharedKeys.v20701, maskMove39), (EN.Certificate.SharedKeys.v20706, maskMove11), (EN.Certificate.SharedKeys.v20769, maskMove12), (EN.Certificate.SharedKeys.v21390, maskMove40), (EN.Certificate.SharedKeys.v21426, maskMove41), (EN.Certificate.SharedKeys.v21426, maskMove73), (EN.Certificate.SharedKeys.v21488, maskMove16), (EN.Certificate.SharedKeys.v20661, maskMove42), (EN.Certificate.SharedKeys.v20701, maskMove43), (EN.Certificate.SharedKeys.v20706, maskMove19), (EN.Certificate.SharedKeys.v20769, maskMove20), (EN.Certificate.SharedKeys.v21390, maskMove44), (EN.Certificate.SharedKeys.v21426, maskMove45), (EN.Certificate.SharedKeys.v21426, maskMove74), (EN.Certificate.SharedKeys.v21488, maskMove24), (EN.Certificate.SharedKeys.v21391, maskMove46), (EN.Certificate.SharedKeys.v21427, maskMove47), (EN.Certificate.SharedKeys.v21431, maskMove27), (EN.Certificate.SharedKeys.v21489, maskMove28), (EN.Certificate.SharedKeys.v21525, maskMove48), (EN.Certificate.SharedKeys.v21534, maskMove49), (EN.Certificate.SharedKeys.v21534, maskMove75), (EN.Certificate.SharedKeys.v21549, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-443399) 16777216, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04464, maskMove67), (EN.Certificate.SharedKeys.v17519, maskMove34), (EN.Certificate.SharedKeys.v17572, maskMove35), (EN.Certificate.SharedKeys.v17581, maskMove3), (EN.Certificate.SharedKeys.v17628, maskMove4), (EN.Certificate.SharedKeys.v20660, maskMove36), (EN.Certificate.SharedKeys.v20700, maskMove37), (EN.Certificate.SharedKeys.v20700, maskMove72), (EN.Certificate.SharedKeys.v20768, maskMove8), (EN.Certificate.SharedKeys.v20661, maskMove38), (EN.Certificate.SharedKeys.v20701, maskMove39), (EN.Certificate.SharedKeys.v20706, maskMove11), (EN.Certificate.SharedKeys.v20769, maskMove12), (EN.Certificate.SharedKeys.v21390, maskMove40), (EN.Certificate.SharedKeys.v21426, maskMove41), (EN.Certificate.SharedKeys.v21426, maskMove73), (EN.Certificate.SharedKeys.v21488, maskMove16), (EN.Certificate.SharedKeys.v20661, maskMove42), (EN.Certificate.SharedKeys.v20701, maskMove43), (EN.Certificate.SharedKeys.v20706, maskMove19), (EN.Certificate.SharedKeys.v20769, maskMove20), (EN.Certificate.SharedKeys.v21390, maskMove44), (EN.Certificate.SharedKeys.v21426, maskMove45), (EN.Certificate.SharedKeys.v21426, maskMove74), (EN.Certificate.SharedKeys.v21488, maskMove24), (EN.Certificate.SharedKeys.v21391, maskMove46), (EN.Certificate.SharedKeys.v21427, maskMove47), (EN.Certificate.SharedKeys.v21431, maskMove27), (EN.Certificate.SharedKeys.v21489, maskMove28), (EN.Certificate.SharedKeys.v21525, maskMove48), (EN.Certificate.SharedKeys.v21534, maskMove49), (EN.Certificate.SharedKeys.v21534, maskMove75), (EN.Certificate.SharedKeys.v21549, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2395699614475736255063126237909) 20282409603651670423947251286016, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04463, maskMove50), (EN.Certificate.SharedKeys.v17524, maskMove51), (EN.Certificate.SharedKeys.v17583, maskMove52), (EN.Certificate.SharedKeys.v17583, maskMove76), (EN.Certificate.SharedKeys.v17633, maskMove10), (EN.Certificate.SharedKeys.v20661, maskMove38), (EN.Certificate.SharedKeys.v20701, maskMove39), (EN.Certificate.SharedKeys.v20706, maskMove11), (EN.Certificate.SharedKeys.v20769, maskMove12), (EN.Certificate.SharedKeys.v20661, maskMove77), (EN.Certificate.SharedKeys.v20706, maskMove54), (EN.Certificate.SharedKeys.v20701, maskMove13), (EN.Certificate.SharedKeys.v20769, maskMove69), (EN.Certificate.SharedKeys.v21390, maskMove40), (EN.Certificate.SharedKeys.v21426, maskMove41), (EN.Certificate.SharedKeys.v21426, maskMove73), (EN.Certificate.SharedKeys.v21488, maskMove16), (EN.Certificate.SharedKeys.v20667, maskMove55), (EN.Certificate.SharedKeys.v20708, maskMove56), (EN.Certificate.SharedKeys.v20708, maskMove78), (EN.Certificate.SharedKeys.v20775, maskMove26), (EN.Certificate.SharedKeys.v21391, maskMove46), (EN.Certificate.SharedKeys.v21427, maskMove47), (EN.Certificate.SharedKeys.v21431, maskMove27), (EN.Certificate.SharedKeys.v21489, maskMove28), (EN.Certificate.SharedKeys.v21391, maskMove79), (EN.Certificate.SharedKeys.v21431, maskMove58), (EN.Certificate.SharedKeys.v21427, maskMove29), (EN.Certificate.SharedKeys.v21489, maskMove71), (EN.Certificate.SharedKeys.v21525, maskMove48), (EN.Certificate.SharedKeys.v21534, maskMove49), (EN.Certificate.SharedKeys.v21534, maskMove75), (EN.Certificate.SharedKeys.v21549, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows03264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 525278
  destination := 3962
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 525310
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 5, 4, 2, 6, 3], #[1, 0, 4, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 526334
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 541662
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 541694
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 542686
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 542718
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 656382
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 657374
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 672734
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 672766
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673790
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1573854
  destination := 8124
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1573886
  destination := 8126
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1574910
  destination := 8190
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1590238
  destination := 16316
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1590270
  destination := 16318
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1591262
  destination := 16318
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1591294
  destination := 16382
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1704958
  destination := 16318
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1705950
  destination := 16318
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1721310
  destination := 32700
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1721342
  destination := 32701
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 4, 3, 5, 6, 1], #[1, 6, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1722366
  destination := 32703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 2047
  destination := 2047
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 17407
  destination := 3967
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 18431
  destination := 4095
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 132095
  destination := 3967
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 133119
  destination := 4095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 148479
  destination := 8127
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 149503
  destination := 8191
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 525311
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 526335
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 541695
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 542719
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 656383
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 657407
  destination := 8191
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 672767
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 673791
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1049599
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1050623
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1065983
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067007
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1180671
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1181695
  destination := 8191
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1197055
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1198079
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1573887
  destination := 8127
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1574911
  destination := 8191
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1590271
  destination := 16319
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1591295
  destination := 16383
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1704959
  destination := 16319
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1705983
  destination := 16383
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1721343
  destination := 32703
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1722367
  destination := 32767
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 17375
  destination := 3963
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18399
  destination := 3967
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 148447
  destination := 8125
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 149471
  destination := 8127
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 541663
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 542687
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 672735
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 673759
  destination := 16319
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1065951
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1066975
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1197023
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1198047
  destination := 16319
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1590239
  destination := 16317
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591263
  destination := 16319
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1721311
  destination := 32701
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722335
  destination := 32703
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 2015
  destination := 1023
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133087
  destination := 3967
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526303
  destination := 3967
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657375
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050591
  destination := 3967
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1181663
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1574879
  destination := 8127
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1705951
  destination := 16319
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 132063
  destination := 3963
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 656351
  destination := 8125
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1180639
  destination := 8125
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1704927
  destination := 16317
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-7926707) 67108864, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04463, maskMove0), (EN.Certificate.SharedKeys.v17524, maskMove1), (EN.Certificate.SharedKeys.v17583, maskMove2), (EN.Certificate.SharedKeys.v17583, maskMove3), (EN.Certificate.SharedKeys.v17633, maskMove4), (EN.Certificate.SharedKeys.v20661, maskMove5), (EN.Certificate.SharedKeys.v20701, maskMove6), (EN.Certificate.SharedKeys.v20706, maskMove7), (EN.Certificate.SharedKeys.v20769, maskMove8), (EN.Certificate.SharedKeys.v20661, maskMove9), (EN.Certificate.SharedKeys.v20706, maskMove10), (EN.Certificate.SharedKeys.v20701, maskMove11), (EN.Certificate.SharedKeys.v20769, maskMove12), (EN.Certificate.SharedKeys.v21390, maskMove13), (EN.Certificate.SharedKeys.v21426, maskMove14), (EN.Certificate.SharedKeys.v21426, maskMove15), (EN.Certificate.SharedKeys.v21488, maskMove16), (EN.Certificate.SharedKeys.v20667, maskMove17), (EN.Certificate.SharedKeys.v20708, maskMove18), (EN.Certificate.SharedKeys.v20708, maskMove19), (EN.Certificate.SharedKeys.v20775, maskMove20), (EN.Certificate.SharedKeys.v21391, maskMove21), (EN.Certificate.SharedKeys.v21427, maskMove22), (EN.Certificate.SharedKeys.v21431, maskMove23), (EN.Certificate.SharedKeys.v21489, maskMove24), (EN.Certificate.SharedKeys.v21391, maskMove25), (EN.Certificate.SharedKeys.v21431, maskMove26), (EN.Certificate.SharedKeys.v21427, maskMove27), (EN.Certificate.SharedKeys.v21489, maskMove28), (EN.Certificate.SharedKeys.v21525, maskMove29), (EN.Certificate.SharedKeys.v21534, maskMove30), (EN.Certificate.SharedKeys.v21534, maskMove31), (EN.Certificate.SharedKeys.v21549, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-184041) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04468, maskMove33), (EN.Certificate.SharedKeys.v16117, maskMove34), (EN.Certificate.SharedKeys.v16134, maskMove35), (EN.Certificate.SharedKeys.v17592, maskMove36), (EN.Certificate.SharedKeys.v17636, maskMove37), (EN.Certificate.SharedKeys.v17592, maskMove38), (EN.Certificate.SharedKeys.v17636, maskMove39), (EN.Certificate.SharedKeys.v20720, maskMove40), (EN.Certificate.SharedKeys.v20779, maskMove41), (EN.Certificate.SharedKeys.v17592, maskMove42), (EN.Certificate.SharedKeys.v17636, maskMove43), (EN.Certificate.SharedKeys.v20720, maskMove44), (EN.Certificate.SharedKeys.v20779, maskMove45), (EN.Certificate.SharedKeys.v20720, maskMove46), (EN.Certificate.SharedKeys.v20779, maskMove47), (EN.Certificate.SharedKeys.v21443, maskMove48), (EN.Certificate.SharedKeys.v21497, maskMove49), (EN.Certificate.SharedKeys.v17592, maskMove50), (EN.Certificate.SharedKeys.v17636, maskMove51), (EN.Certificate.SharedKeys.v20720, maskMove52), (EN.Certificate.SharedKeys.v20779, maskMove53), (EN.Certificate.SharedKeys.v20720, maskMove54), (EN.Certificate.SharedKeys.v20779, maskMove55), (EN.Certificate.SharedKeys.v21443, maskMove56), (EN.Certificate.SharedKeys.v21497, maskMove57), (EN.Certificate.SharedKeys.v20720, maskMove58), (EN.Certificate.SharedKeys.v20779, maskMove59), (EN.Certificate.SharedKeys.v21443, maskMove60), (EN.Certificate.SharedKeys.v21497, maskMove61), (EN.Certificate.SharedKeys.v21443, maskMove62), (EN.Certificate.SharedKeys.v21497, maskMove63), (EN.Certificate.SharedKeys.v21537, maskMove64), (EN.Certificate.SharedKeys.v21550, maskMove65)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-184041) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04467, maskMove66), (EN.Certificate.SharedKeys.v17527, maskMove67), (EN.Certificate.SharedKeys.v17592, maskMove36), (EN.Certificate.SharedKeys.v17592, maskMove68), (EN.Certificate.SharedKeys.v17636, maskMove37), (EN.Certificate.SharedKeys.v20671, maskMove69), (EN.Certificate.SharedKeys.v20720, maskMove40), (EN.Certificate.SharedKeys.v20720, maskMove70), (EN.Certificate.SharedKeys.v20779, maskMove41), (EN.Certificate.SharedKeys.v20671, maskMove71), (EN.Certificate.SharedKeys.v20720, maskMove44), (EN.Certificate.SharedKeys.v20720, maskMove72), (EN.Certificate.SharedKeys.v20779, maskMove45), (EN.Certificate.SharedKeys.v21399, maskMove73), (EN.Certificate.SharedKeys.v21443, maskMove48), (EN.Certificate.SharedKeys.v21443, maskMove74), (EN.Certificate.SharedKeys.v21497, maskMove49), (EN.Certificate.SharedKeys.v20671, maskMove75), (EN.Certificate.SharedKeys.v20720, maskMove52), (EN.Certificate.SharedKeys.v20720, maskMove76), (EN.Certificate.SharedKeys.v20779, maskMove53), (EN.Certificate.SharedKeys.v21399, maskMove77), (EN.Certificate.SharedKeys.v21443, maskMove56), (EN.Certificate.SharedKeys.v21443, maskMove78), (EN.Certificate.SharedKeys.v21497, maskMove57), (EN.Certificate.SharedKeys.v21399, maskMove79), (EN.Certificate.SharedKeys.v21443, maskMove60), (EN.Certificate.SharedKeys.v21443, maskMove80), (EN.Certificate.SharedKeys.v21497, maskMove61), (EN.Certificate.SharedKeys.v21526, maskMove81), (EN.Certificate.SharedKeys.v21537, maskMove64), (EN.Certificate.SharedKeys.v21537, maskMove82), (EN.Certificate.SharedKeys.v21550, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def row5 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (639501) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04473, maskMove83), (EN.Certificate.SharedKeys.v16118, maskMove34), (EN.Certificate.SharedKeys.v16135, maskMove35), (EN.Certificate.SharedKeys.v17593, maskMove36), (EN.Certificate.SharedKeys.v17637, maskMove37), (EN.Certificate.SharedKeys.v17595, maskMove38), (EN.Certificate.SharedKeys.v17638, maskMove39), (EN.Certificate.SharedKeys.v20722, maskMove40), (EN.Certificate.SharedKeys.v20781, maskMove41), (EN.Certificate.SharedKeys.v17595, maskMove42), (EN.Certificate.SharedKeys.v17638, maskMove43), (EN.Certificate.SharedKeys.v20722, maskMove44), (EN.Certificate.SharedKeys.v20781, maskMove45), (EN.Certificate.SharedKeys.v20723, maskMove46), (EN.Certificate.SharedKeys.v20782, maskMove47), (EN.Certificate.SharedKeys.v21445, maskMove48), (EN.Certificate.SharedKeys.v21499, maskMove49), (EN.Certificate.SharedKeys.v17595, maskMove50), (EN.Certificate.SharedKeys.v17638, maskMove51), (EN.Certificate.SharedKeys.v20722, maskMove52), (EN.Certificate.SharedKeys.v20781, maskMove53), (EN.Certificate.SharedKeys.v20723, maskMove54), (EN.Certificate.SharedKeys.v20782, maskMove55), (EN.Certificate.SharedKeys.v21445, maskMove56), (EN.Certificate.SharedKeys.v21499, maskMove57), (EN.Certificate.SharedKeys.v20723, maskMove58), (EN.Certificate.SharedKeys.v20782, maskMove59), (EN.Certificate.SharedKeys.v21445, maskMove60), (EN.Certificate.SharedKeys.v21499, maskMove61), (EN.Certificate.SharedKeys.v21446, maskMove62), (EN.Certificate.SharedKeys.v21500, maskMove63), (EN.Certificate.SharedKeys.v21539, maskMove64), (EN.Certificate.SharedKeys.v21552, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-23845) 8388608, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04472, maskMove83), (EN.Certificate.SharedKeys.v16120, maskMove84), (EN.Certificate.SharedKeys.v16135, maskMove35), (EN.Certificate.SharedKeys.v17596, maskMove68), (EN.Certificate.SharedKeys.v17637, maskMove37), (EN.Certificate.SharedKeys.v17597, maskMove85), (EN.Certificate.SharedKeys.v17638, maskMove39), (EN.Certificate.SharedKeys.v20724, maskMove70), (EN.Certificate.SharedKeys.v20781, maskMove41), (EN.Certificate.SharedKeys.v17597, maskMove86), (EN.Certificate.SharedKeys.v17638, maskMove43), (EN.Certificate.SharedKeys.v20724, maskMove72), (EN.Certificate.SharedKeys.v20781, maskMove45), (EN.Certificate.SharedKeys.v20725, maskMove87), (EN.Certificate.SharedKeys.v20782, maskMove47), (EN.Certificate.SharedKeys.v21447, maskMove74), (EN.Certificate.SharedKeys.v21499, maskMove49), (EN.Certificate.SharedKeys.v17597, maskMove88), (EN.Certificate.SharedKeys.v17638, maskMove51), (EN.Certificate.SharedKeys.v20724, maskMove76), (EN.Certificate.SharedKeys.v20781, maskMove53), (EN.Certificate.SharedKeys.v20725, maskMove89), (EN.Certificate.SharedKeys.v20782, maskMove55), (EN.Certificate.SharedKeys.v21447, maskMove78), (EN.Certificate.SharedKeys.v21499, maskMove57), (EN.Certificate.SharedKeys.v20725, maskMove90), (EN.Certificate.SharedKeys.v20782, maskMove59), (EN.Certificate.SharedKeys.v21447, maskMove80), (EN.Certificate.SharedKeys.v21499, maskMove61), (EN.Certificate.SharedKeys.v21448, maskMove91), (EN.Certificate.SharedKeys.v21500, maskMove63), (EN.Certificate.SharedKeys.v21540, maskMove82), (EN.Certificate.SharedKeys.v21552, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (125541) 33554432, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04471, maskMove83), (EN.Certificate.SharedKeys.v17528, maskMove67), (EN.Certificate.SharedKeys.v17593, maskMove36), (EN.Certificate.SharedKeys.v17596, maskMove68), (EN.Certificate.SharedKeys.v17637, maskMove37), (EN.Certificate.SharedKeys.v20672, maskMove69), (EN.Certificate.SharedKeys.v20722, maskMove40), (EN.Certificate.SharedKeys.v20724, maskMove70), (EN.Certificate.SharedKeys.v20781, maskMove41), (EN.Certificate.SharedKeys.v20672, maskMove71), (EN.Certificate.SharedKeys.v20722, maskMove44), (EN.Certificate.SharedKeys.v20724, maskMove72), (EN.Certificate.SharedKeys.v20781, maskMove45), (EN.Certificate.SharedKeys.v21400, maskMove73), (EN.Certificate.SharedKeys.v21445, maskMove48), (EN.Certificate.SharedKeys.v21447, maskMove74), (EN.Certificate.SharedKeys.v21499, maskMove49), (EN.Certificate.SharedKeys.v20672, maskMove75), (EN.Certificate.SharedKeys.v20722, maskMove52), (EN.Certificate.SharedKeys.v20724, maskMove76), (EN.Certificate.SharedKeys.v20781, maskMove53), (EN.Certificate.SharedKeys.v21400, maskMove77), (EN.Certificate.SharedKeys.v21445, maskMove56), (EN.Certificate.SharedKeys.v21447, maskMove78), (EN.Certificate.SharedKeys.v21499, maskMove57), (EN.Certificate.SharedKeys.v21400, maskMove79), (EN.Certificate.SharedKeys.v21445, maskMove60), (EN.Certificate.SharedKeys.v21447, maskMove80), (EN.Certificate.SharedKeys.v21499, maskMove61), (EN.Certificate.SharedKeys.v21527, maskMove81), (EN.Certificate.SharedKeys.v21539, maskMove64), (EN.Certificate.SharedKeys.v21540, maskMove82), (EN.Certificate.SharedKeys.v21552, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-13549) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04470, maskMove92), (EN.Certificate.SharedKeys.v17529, maskMove93), (EN.Certificate.SharedKeys.v17595, maskMove38), (EN.Certificate.SharedKeys.v17597, maskMove85), (EN.Certificate.SharedKeys.v17638, maskMove39), (EN.Certificate.SharedKeys.v20672, maskMove69), (EN.Certificate.SharedKeys.v20722, maskMove40), (EN.Certificate.SharedKeys.v20724, maskMove70), (EN.Certificate.SharedKeys.v20781, maskMove41), (EN.Certificate.SharedKeys.v20673, maskMove94), (EN.Certificate.SharedKeys.v20723, maskMove46), (EN.Certificate.SharedKeys.v20725, maskMove87), (EN.Certificate.SharedKeys.v20782, maskMove47), (EN.Certificate.SharedKeys.v21400, maskMove73), (EN.Certificate.SharedKeys.v21445, maskMove48), (EN.Certificate.SharedKeys.v21447, maskMove74), (EN.Certificate.SharedKeys.v21499, maskMove49), (EN.Certificate.SharedKeys.v20673, maskMove95), (EN.Certificate.SharedKeys.v20723, maskMove54), (EN.Certificate.SharedKeys.v20725, maskMove89), (EN.Certificate.SharedKeys.v20782, maskMove55), (EN.Certificate.SharedKeys.v21400, maskMove77), (EN.Certificate.SharedKeys.v21445, maskMove56), (EN.Certificate.SharedKeys.v21447, maskMove78), (EN.Certificate.SharedKeys.v21499, maskMove57), (EN.Certificate.SharedKeys.v21401, maskMove96), (EN.Certificate.SharedKeys.v21446, maskMove62), (EN.Certificate.SharedKeys.v21448, maskMove91), (EN.Certificate.SharedKeys.v21500, maskMove63), (EN.Certificate.SharedKeys.v21527, maskMove81), (EN.Certificate.SharedKeys.v21539, maskMove64), (EN.Certificate.SharedKeys.v21540, maskMove82), (EN.Certificate.SharedKeys.v21552, maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-13549) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-13549) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (509169) 67108864, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04478, maskMove83), (EN.Certificate.SharedKeys.v16121, maskMove34), (EN.Certificate.SharedKeys.v16136, maskMove35), (EN.Certificate.SharedKeys.v17599, maskMove36), (EN.Certificate.SharedKeys.v17640, maskMove37), (EN.Certificate.SharedKeys.v17610, maskMove38), (EN.Certificate.SharedKeys.v17647, maskMove39), (EN.Certificate.SharedKeys.v20733, maskMove40), (EN.Certificate.SharedKeys.v20791, maskMove41), (EN.Certificate.SharedKeys.v17610, maskMove42), (EN.Certificate.SharedKeys.v17647, maskMove43), (EN.Certificate.SharedKeys.v20733, maskMove44), (EN.Certificate.SharedKeys.v20791, maskMove45), (EN.Certificate.SharedKeys.v20741, maskMove46), (EN.Certificate.SharedKeys.v20799, maskMove47), (EN.Certificate.SharedKeys.v21456, maskMove48), (EN.Certificate.SharedKeys.v21509, maskMove49), (EN.Certificate.SharedKeys.v17610, maskMove50), (EN.Certificate.SharedKeys.v17647, maskMove51), (EN.Certificate.SharedKeys.v20733, maskMove52), (EN.Certificate.SharedKeys.v20791, maskMove53), (EN.Certificate.SharedKeys.v20741, maskMove54), (EN.Certificate.SharedKeys.v20799, maskMove55), (EN.Certificate.SharedKeys.v21456, maskMove56), (EN.Certificate.SharedKeys.v21509, maskMove57), (EN.Certificate.SharedKeys.v20741, maskMove58), (EN.Certificate.SharedKeys.v20799, maskMove59), (EN.Certificate.SharedKeys.v21456, maskMove60), (EN.Certificate.SharedKeys.v21509, maskMove61), (EN.Certificate.SharedKeys.v21464, maskMove62), (EN.Certificate.SharedKeys.v21517, maskMove63), (EN.Certificate.SharedKeys.v21542, maskMove64), (EN.Certificate.SharedKeys.v21554, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-720057) 67108864, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04477, maskMove83), (EN.Certificate.SharedKeys.v16128, maskMove84), (EN.Certificate.SharedKeys.v16136, maskMove35), (EN.Certificate.SharedKeys.v17616, maskMove68), (EN.Certificate.SharedKeys.v17640, maskMove37), (EN.Certificate.SharedKeys.v17619, maskMove85), (EN.Certificate.SharedKeys.v17647, maskMove39), (EN.Certificate.SharedKeys.v20747, maskMove70), (EN.Certificate.SharedKeys.v20791, maskMove41), (EN.Certificate.SharedKeys.v17619, maskMove86), (EN.Certificate.SharedKeys.v17647, maskMove43), (EN.Certificate.SharedKeys.v20747, maskMove72), (EN.Certificate.SharedKeys.v20791, maskMove45), (EN.Certificate.SharedKeys.v20752, maskMove87), (EN.Certificate.SharedKeys.v20799, maskMove47), (EN.Certificate.SharedKeys.v21468, maskMove74), (EN.Certificate.SharedKeys.v21509, maskMove49), (EN.Certificate.SharedKeys.v17619, maskMove88), (EN.Certificate.SharedKeys.v17647, maskMove51), (EN.Certificate.SharedKeys.v20747, maskMove76), (EN.Certificate.SharedKeys.v20791, maskMove53), (EN.Certificate.SharedKeys.v20752, maskMove89), (EN.Certificate.SharedKeys.v20799, maskMove55), (EN.Certificate.SharedKeys.v21468, maskMove78), (EN.Certificate.SharedKeys.v21509, maskMove57), (EN.Certificate.SharedKeys.v20752, maskMove90), (EN.Certificate.SharedKeys.v20799, maskMove59), (EN.Certificate.SharedKeys.v21468, maskMove80), (EN.Certificate.SharedKeys.v21509, maskMove61), (EN.Certificate.SharedKeys.v21473, maskMove91), (EN.Certificate.SharedKeys.v21517, maskMove63), (EN.Certificate.SharedKeys.v21546, maskMove82), (EN.Certificate.SharedKeys.v21554, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1081435) 67108864, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04476, maskMove83), (EN.Certificate.SharedKeys.v17531, maskMove67), (EN.Certificate.SharedKeys.v17599, maskMove36), (EN.Certificate.SharedKeys.v17616, maskMove68), (EN.Certificate.SharedKeys.v17640, maskMove37), (EN.Certificate.SharedKeys.v20675, maskMove69), (EN.Certificate.SharedKeys.v20733, maskMove40), (EN.Certificate.SharedKeys.v20747, maskMove70), (EN.Certificate.SharedKeys.v20791, maskMove41), (EN.Certificate.SharedKeys.v20675, maskMove71), (EN.Certificate.SharedKeys.v20733, maskMove44), (EN.Certificate.SharedKeys.v20747, maskMove72), (EN.Certificate.SharedKeys.v20791, maskMove45), (EN.Certificate.SharedKeys.v21403, maskMove73), (EN.Certificate.SharedKeys.v21456, maskMove48), (EN.Certificate.SharedKeys.v21468, maskMove74), (EN.Certificate.SharedKeys.v21509, maskMove49), (EN.Certificate.SharedKeys.v20675, maskMove75), (EN.Certificate.SharedKeys.v20733, maskMove52), (EN.Certificate.SharedKeys.v20747, maskMove76), (EN.Certificate.SharedKeys.v20791, maskMove53), (EN.Certificate.SharedKeys.v21403, maskMove77), (EN.Certificate.SharedKeys.v21456, maskMove56), (EN.Certificate.SharedKeys.v21468, maskMove78), (EN.Certificate.SharedKeys.v21509, maskMove57), (EN.Certificate.SharedKeys.v21403, maskMove79), (EN.Certificate.SharedKeys.v21456, maskMove60), (EN.Certificate.SharedKeys.v21468, maskMove80), (EN.Certificate.SharedKeys.v21509, maskMove61), (EN.Certificate.SharedKeys.v21529, maskMove81), (EN.Certificate.SharedKeys.v21542, maskMove64), (EN.Certificate.SharedKeys.v21546, maskMove82), (EN.Certificate.SharedKeys.v21554, maskMove65)]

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

end EN.Certificate.ReplayDegreeRows.Rows03280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 132063
  destination := 3963
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 132095
  destination := 3967
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 133087
  destination := 3967
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 133119
  destination := 4095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 148447
  destination := 8125
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 148479
  destination := 8127
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149471
  destination := 8127
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 149503
  destination := 8191
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 656351
  destination := 8125
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 656383
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 657375
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 657407
  destination := 8191
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 672735
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 672767
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673759
  destination := 16319
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673791
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1180639
  destination := 8125
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1180671
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1181663
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1181695
  destination := 8191
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1197023
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1197055
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198047
  destination := 16319
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1198079
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1704927
  destination := 16317
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1704959
  destination := 16319
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1705951
  destination := 16319
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1705983
  destination := 16383
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1721311
  destination := 32701
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1721343
  destination := 32703
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722335
  destination := 32703
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1722367
  destination := 32767
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 2047
  destination := 2047
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 17407
  destination := 3967
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 18431
  destination := 4095
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 525311
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 526335
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 541695
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 542719
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1049599
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1050623
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1065983
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067007
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1573887
  destination := 8127
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1574911
  destination := 8191
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1590271
  destination := 16319
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1591295
  destination := 16383
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 2015
  destination := 1023
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18399
  destination := 3967
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 526303
  destination := 3967
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 542687
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1050591
  destination := 3967
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1066975
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1574879
  destination := 8127
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1591263
  destination := 16319
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 17375
  destination := 3963
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 541663
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1065951
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1590239
  destination := 16317
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 525279
  destination := 3963
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1573855
  destination := 8125
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133119
  destination := 4095
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 657407
  destination := 8191
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1181695
  destination := 8191
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1705983
  destination := 16383
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-70963) 16777216, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04475, maskMove0), (EN.Certificate.SharedKeys.v17536, maskMove1), (EN.Certificate.SharedKeys.v17610, maskMove2), (EN.Certificate.SharedKeys.v17619, maskMove3), (EN.Certificate.SharedKeys.v17647, maskMove4), (EN.Certificate.SharedKeys.v20675, maskMove5), (EN.Certificate.SharedKeys.v20733, maskMove6), (EN.Certificate.SharedKeys.v20747, maskMove7), (EN.Certificate.SharedKeys.v20791, maskMove8), (EN.Certificate.SharedKeys.v20683, maskMove9), (EN.Certificate.SharedKeys.v20741, maskMove10), (EN.Certificate.SharedKeys.v20752, maskMove11), (EN.Certificate.SharedKeys.v20799, maskMove12), (EN.Certificate.SharedKeys.v21403, maskMove13), (EN.Certificate.SharedKeys.v21456, maskMove14), (EN.Certificate.SharedKeys.v21468, maskMove15), (EN.Certificate.SharedKeys.v21509, maskMove16), (EN.Certificate.SharedKeys.v20683, maskMove17), (EN.Certificate.SharedKeys.v20741, maskMove18), (EN.Certificate.SharedKeys.v20752, maskMove19), (EN.Certificate.SharedKeys.v20799, maskMove20), (EN.Certificate.SharedKeys.v21403, maskMove21), (EN.Certificate.SharedKeys.v21456, maskMove22), (EN.Certificate.SharedKeys.v21468, maskMove23), (EN.Certificate.SharedKeys.v21509, maskMove24), (EN.Certificate.SharedKeys.v21411, maskMove25), (EN.Certificate.SharedKeys.v21464, maskMove26), (EN.Certificate.SharedKeys.v21473, maskMove27), (EN.Certificate.SharedKeys.v21517, maskMove28), (EN.Certificate.SharedKeys.v21529, maskMove29), (EN.Certificate.SharedKeys.v21542, maskMove30), (EN.Certificate.SharedKeys.v21546, maskMove31), (EN.Certificate.SharedKeys.v21554, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-70963) 16777216, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-70963) 16777216, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-207563) 16777216, #[(⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04483, maskMove33), (EN.Certificate.SharedKeys.v16122, maskMove34), (EN.Certificate.SharedKeys.v16137, maskMove35), (EN.Certificate.SharedKeys.v17601, maskMove36), (EN.Certificate.SharedKeys.v17642, maskMove37), (EN.Certificate.SharedKeys.v17601, maskMove2), (EN.Certificate.SharedKeys.v17642, maskMove4), (EN.Certificate.SharedKeys.v20734, maskMove6), (EN.Certificate.SharedKeys.v20792, maskMove8), (EN.Certificate.SharedKeys.v17611, maskMove38), (EN.Certificate.SharedKeys.v17648, maskMove39), (EN.Certificate.SharedKeys.v20735, maskMove40), (EN.Certificate.SharedKeys.v20793, maskMove41), (EN.Certificate.SharedKeys.v20735, maskMove10), (EN.Certificate.SharedKeys.v20793, maskMove12), (EN.Certificate.SharedKeys.v21457, maskMove14), (EN.Certificate.SharedKeys.v21510, maskMove16), (EN.Certificate.SharedKeys.v17611, maskMove42), (EN.Certificate.SharedKeys.v17648, maskMove43), (EN.Certificate.SharedKeys.v20735, maskMove44), (EN.Certificate.SharedKeys.v20793, maskMove45), (EN.Certificate.SharedKeys.v20735, maskMove18), (EN.Certificate.SharedKeys.v20793, maskMove20), (EN.Certificate.SharedKeys.v21457, maskMove22), (EN.Certificate.SharedKeys.v21510, maskMove24), (EN.Certificate.SharedKeys.v20742, maskMove46), (EN.Certificate.SharedKeys.v20800, maskMove47), (EN.Certificate.SharedKeys.v21458, maskMove48), (EN.Certificate.SharedKeys.v21511, maskMove49), (EN.Certificate.SharedKeys.v21458, maskMove26), (EN.Certificate.SharedKeys.v21511, maskMove28), (EN.Certificate.SharedKeys.v21543, maskMove30), (EN.Certificate.SharedKeys.v21555, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-684521) 33554432, #[(⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04482, maskMove33), (EN.Certificate.SharedKeys.v16129, maskMove50), (EN.Certificate.SharedKeys.v16137, maskMove35), (EN.Certificate.SharedKeys.v17617, maskMove51), (EN.Certificate.SharedKeys.v17642, maskMove37), (EN.Certificate.SharedKeys.v17617, maskMove3), (EN.Certificate.SharedKeys.v17642, maskMove4), (EN.Certificate.SharedKeys.v20748, maskMove7), (EN.Certificate.SharedKeys.v20792, maskMove8), (EN.Certificate.SharedKeys.v17620, maskMove52), (EN.Certificate.SharedKeys.v17648, maskMove39), (EN.Certificate.SharedKeys.v20749, maskMove53), (EN.Certificate.SharedKeys.v20793, maskMove41), (EN.Certificate.SharedKeys.v20749, maskMove11), (EN.Certificate.SharedKeys.v20793, maskMove12), (EN.Certificate.SharedKeys.v21469, maskMove15), (EN.Certificate.SharedKeys.v21510, maskMove16), (EN.Certificate.SharedKeys.v17620, maskMove54), (EN.Certificate.SharedKeys.v17648, maskMove43), (EN.Certificate.SharedKeys.v20749, maskMove55), (EN.Certificate.SharedKeys.v20793, maskMove45), (EN.Certificate.SharedKeys.v20749, maskMove19), (EN.Certificate.SharedKeys.v20793, maskMove20), (EN.Certificate.SharedKeys.v21469, maskMove23), (EN.Certificate.SharedKeys.v21510, maskMove24), (EN.Certificate.SharedKeys.v20753, maskMove56), (EN.Certificate.SharedKeys.v20800, maskMove47), (EN.Certificate.SharedKeys.v21470, maskMove57), (EN.Certificate.SharedKeys.v21511, maskMove49), (EN.Certificate.SharedKeys.v21470, maskMove27), (EN.Certificate.SharedKeys.v21511, maskMove28), (EN.Certificate.SharedKeys.v21547, maskMove31), (EN.Certificate.SharedKeys.v21555, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (704981) 67108864, #[(⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04481, maskMove58), (EN.Certificate.SharedKeys.v17532, maskMove59), (EN.Certificate.SharedKeys.v17601, maskMove36), (EN.Certificate.SharedKeys.v17617, maskMove51), (EN.Certificate.SharedKeys.v17642, maskMove37), (EN.Certificate.SharedKeys.v20676, maskMove5), (EN.Certificate.SharedKeys.v20734, maskMove6), (EN.Certificate.SharedKeys.v20748, maskMove7), (EN.Certificate.SharedKeys.v20792, maskMove8), (EN.Certificate.SharedKeys.v20677, maskMove60), (EN.Certificate.SharedKeys.v20735, maskMove40), (EN.Certificate.SharedKeys.v20749, maskMove53), (EN.Certificate.SharedKeys.v20793, maskMove41), (EN.Certificate.SharedKeys.v21404, maskMove13), (EN.Certificate.SharedKeys.v21457, maskMove14), (EN.Certificate.SharedKeys.v21469, maskMove15), (EN.Certificate.SharedKeys.v21510, maskMove16), (EN.Certificate.SharedKeys.v20677, maskMove61), (EN.Certificate.SharedKeys.v20735, maskMove44), (EN.Certificate.SharedKeys.v20749, maskMove55), (EN.Certificate.SharedKeys.v20793, maskMove45), (EN.Certificate.SharedKeys.v21404, maskMove21), (EN.Certificate.SharedKeys.v21457, maskMove22), (EN.Certificate.SharedKeys.v21469, maskMove23), (EN.Certificate.SharedKeys.v21510, maskMove24), (EN.Certificate.SharedKeys.v21405, maskMove62), (EN.Certificate.SharedKeys.v21458, maskMove48), (EN.Certificate.SharedKeys.v21470, maskMove57), (EN.Certificate.SharedKeys.v21511, maskMove49), (EN.Certificate.SharedKeys.v21530, maskMove29), (EN.Certificate.SharedKeys.v21543, maskMove30), (EN.Certificate.SharedKeys.v21547, maskMove31), (EN.Certificate.SharedKeys.v21555, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (704981) 67108864, #[(⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (118433) 67108864, #[(⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04480, maskMove63), (EN.Certificate.SharedKeys.v17537, maskMove64), (EN.Certificate.SharedKeys.v17611, maskMove38), (EN.Certificate.SharedKeys.v17620, maskMove52), (EN.Certificate.SharedKeys.v17648, maskMove39), (EN.Certificate.SharedKeys.v20677, maskMove60), (EN.Certificate.SharedKeys.v20735, maskMove40), (EN.Certificate.SharedKeys.v20749, maskMove53), (EN.Certificate.SharedKeys.v20793, maskMove41), (EN.Certificate.SharedKeys.v20677, maskMove9), (EN.Certificate.SharedKeys.v20735, maskMove10), (EN.Certificate.SharedKeys.v20749, maskMove11), (EN.Certificate.SharedKeys.v20793, maskMove12), (EN.Certificate.SharedKeys.v21404, maskMove13), (EN.Certificate.SharedKeys.v21457, maskMove14), (EN.Certificate.SharedKeys.v21469, maskMove15), (EN.Certificate.SharedKeys.v21510, maskMove16), (EN.Certificate.SharedKeys.v20684, maskMove65), (EN.Certificate.SharedKeys.v20742, maskMove46), (EN.Certificate.SharedKeys.v20753, maskMove56), (EN.Certificate.SharedKeys.v20800, maskMove47), (EN.Certificate.SharedKeys.v21405, maskMove62), (EN.Certificate.SharedKeys.v21458, maskMove48), (EN.Certificate.SharedKeys.v21470, maskMove57), (EN.Certificate.SharedKeys.v21511, maskMove49), (EN.Certificate.SharedKeys.v21405, maskMove25), (EN.Certificate.SharedKeys.v21458, maskMove26), (EN.Certificate.SharedKeys.v21470, maskMove27), (EN.Certificate.SharedKeys.v21511, maskMove28), (EN.Certificate.SharedKeys.v21530, maskMove29), (EN.Certificate.SharedKeys.v21543, maskMove30), (EN.Certificate.SharedKeys.v21547, maskMove31), (EN.Certificate.SharedKeys.v21555, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (118433) 67108864, #[(⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-262371) 67108864, #[(⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04487, maskMove66), (EN.Certificate.SharedKeys.v16124, maskMove34), (EN.Certificate.SharedKeys.v16138, maskMove35), (EN.Certificate.SharedKeys.v17602, maskMove36), (EN.Certificate.SharedKeys.v17643, maskMove37), (EN.Certificate.SharedKeys.v17613, maskMove2), (EN.Certificate.SharedKeys.v17649, maskMove4), (EN.Certificate.SharedKeys.v20736, maskMove6), (EN.Certificate.SharedKeys.v20794, maskMove8), (EN.Certificate.SharedKeys.v17613, maskMove38), (EN.Certificate.SharedKeys.v17649, maskMove39), (EN.Certificate.SharedKeys.v20736, maskMove40), (EN.Certificate.SharedKeys.v20794, maskMove41), (EN.Certificate.SharedKeys.v20744, maskMove10), (EN.Certificate.SharedKeys.v20801, maskMove12), (EN.Certificate.SharedKeys.v21459, maskMove14), (EN.Certificate.SharedKeys.v21512, maskMove16), (EN.Certificate.SharedKeys.v17613, maskMove42), (EN.Certificate.SharedKeys.v17649, maskMove43), (EN.Certificate.SharedKeys.v20736, maskMove44), (EN.Certificate.SharedKeys.v20794, maskMove45), (EN.Certificate.SharedKeys.v20744, maskMove18), (EN.Certificate.SharedKeys.v20801, maskMove20), (EN.Certificate.SharedKeys.v21459, maskMove22), (EN.Certificate.SharedKeys.v21512, maskMove24), (EN.Certificate.SharedKeys.v20744, maskMove46), (EN.Certificate.SharedKeys.v20801, maskMove47), (EN.Certificate.SharedKeys.v21459, maskMove48), (EN.Certificate.SharedKeys.v21512, maskMove49), (EN.Certificate.SharedKeys.v21466, maskMove26), (EN.Certificate.SharedKeys.v21518, maskMove28), (EN.Certificate.SharedKeys.v21544, maskMove30), (EN.Certificate.SharedKeys.v21556, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-262371) 67108864, #[(⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-234551) 67108864, #[(⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04486, maskMove33), (EN.Certificate.SharedKeys.v17533, maskMove59), (EN.Certificate.SharedKeys.v17602, maskMove36), (EN.Certificate.SharedKeys.v17602, maskMove51), (EN.Certificate.SharedKeys.v17643, maskMove37), (EN.Certificate.SharedKeys.v20678, maskMove5), (EN.Certificate.SharedKeys.v20736, maskMove6), (EN.Certificate.SharedKeys.v20736, maskMove7), (EN.Certificate.SharedKeys.v20794, maskMove8), (EN.Certificate.SharedKeys.v20678, maskMove60), (EN.Certificate.SharedKeys.v20736, maskMove40), (EN.Certificate.SharedKeys.v20736, maskMove53), (EN.Certificate.SharedKeys.v20794, maskMove41), (EN.Certificate.SharedKeys.v21406, maskMove13), (EN.Certificate.SharedKeys.v21459, maskMove14), (EN.Certificate.SharedKeys.v21459, maskMove15), (EN.Certificate.SharedKeys.v21512, maskMove16), (EN.Certificate.SharedKeys.v20678, maskMove61), (EN.Certificate.SharedKeys.v20736, maskMove44), (EN.Certificate.SharedKeys.v20736, maskMove55), (EN.Certificate.SharedKeys.v20794, maskMove45), (EN.Certificate.SharedKeys.v21406, maskMove21), (EN.Certificate.SharedKeys.v21459, maskMove22), (EN.Certificate.SharedKeys.v21459, maskMove23), (EN.Certificate.SharedKeys.v21512, maskMove24), (EN.Certificate.SharedKeys.v21406, maskMove62), (EN.Certificate.SharedKeys.v21459, maskMove48), (EN.Certificate.SharedKeys.v21459, maskMove57), (EN.Certificate.SharedKeys.v21512, maskMove49), (EN.Certificate.SharedKeys.v21531, maskMove29), (EN.Certificate.SharedKeys.v21544, maskMove30), (EN.Certificate.SharedKeys.v21544, maskMove31), (EN.Certificate.SharedKeys.v21556, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-166131) 16777216, #[(⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04485, maskMove0), (EN.Certificate.SharedKeys.v17538, maskMove1), (EN.Certificate.SharedKeys.v17613, maskMove2), (EN.Certificate.SharedKeys.v17613, maskMove3), (EN.Certificate.SharedKeys.v17649, maskMove4), (EN.Certificate.SharedKeys.v20678, maskMove5), (EN.Certificate.SharedKeys.v20736, maskMove6), (EN.Certificate.SharedKeys.v20736, maskMove7), (EN.Certificate.SharedKeys.v20794, maskMove8), (EN.Certificate.SharedKeys.v20685, maskMove9), (EN.Certificate.SharedKeys.v20744, maskMove10), (EN.Certificate.SharedKeys.v20744, maskMove11), (EN.Certificate.SharedKeys.v20801, maskMove12), (EN.Certificate.SharedKeys.v21406, maskMove13), (EN.Certificate.SharedKeys.v21459, maskMove14), (EN.Certificate.SharedKeys.v21459, maskMove15), (EN.Certificate.SharedKeys.v21512, maskMove16), (EN.Certificate.SharedKeys.v20685, maskMove17), (EN.Certificate.SharedKeys.v20744, maskMove18), (EN.Certificate.SharedKeys.v20744, maskMove19), (EN.Certificate.SharedKeys.v20801, maskMove20), (EN.Certificate.SharedKeys.v21406, maskMove21), (EN.Certificate.SharedKeys.v21459, maskMove22), (EN.Certificate.SharedKeys.v21459, maskMove23), (EN.Certificate.SharedKeys.v21512, maskMove24), (EN.Certificate.SharedKeys.v21412, maskMove25), (EN.Certificate.SharedKeys.v21466, maskMove26), (EN.Certificate.SharedKeys.v21466, maskMove27), (EN.Certificate.SharedKeys.v21518, maskMove28), (EN.Certificate.SharedKeys.v21531, maskMove29), (EN.Certificate.SharedKeys.v21544, maskMove30), (EN.Certificate.SharedKeys.v21544, maskMove31), (EN.Certificate.SharedKeys.v21556, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-166131) 16777216, #[(⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-166131) 16777216, #[(⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (124915) 8388608, #[(⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04491, maskMove67), (EN.Certificate.SharedKeys.v16125, maskMove34), (EN.Certificate.SharedKeys.v16139, maskMove35), (EN.Certificate.SharedKeys.v17603, maskMove36), (EN.Certificate.SharedKeys.v17645, maskMove37), (EN.Certificate.SharedKeys.v17612, maskMove2), (EN.Certificate.SharedKeys.v17645, maskMove68), (EN.Certificate.SharedKeys.v20737, maskMove6), (EN.Certificate.SharedKeys.v20795, maskMove8), (EN.Certificate.SharedKeys.v17614, maskMove38), (EN.Certificate.SharedKeys.v17650, maskMove39), (EN.Certificate.SharedKeys.v20738, maskMove40), (EN.Certificate.SharedKeys.v20796, maskMove41), (EN.Certificate.SharedKeys.v20743, maskMove10), (EN.Certificate.SharedKeys.v20796, maskMove69), (EN.Certificate.SharedKeys.v21460, maskMove14), (EN.Certificate.SharedKeys.v21513, maskMove16), (EN.Certificate.SharedKeys.v17614, maskMove42), (EN.Certificate.SharedKeys.v17650, maskMove43), (EN.Certificate.SharedKeys.v20738, maskMove44), (EN.Certificate.SharedKeys.v20796, maskMove45), (EN.Certificate.SharedKeys.v20743, maskMove18), (EN.Certificate.SharedKeys.v20796, maskMove70), (EN.Certificate.SharedKeys.v21460, maskMove22), (EN.Certificate.SharedKeys.v21513, maskMove24), (EN.Certificate.SharedKeys.v20745, maskMove46), (EN.Certificate.SharedKeys.v20802, maskMove47), (EN.Certificate.SharedKeys.v21461, maskMove48), (EN.Certificate.SharedKeys.v21514, maskMove49), (EN.Certificate.SharedKeys.v21465, maskMove26), (EN.Certificate.SharedKeys.v21514, maskMove71), (EN.Certificate.SharedKeys.v21545, maskMove30), (EN.Certificate.SharedKeys.v21557, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows03296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 2047
  destination := 2047
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 17407
  destination := 3967
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 18431
  destination := 4095
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 132095
  destination := 3967
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 133119
  destination := 4095
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 148479
  destination := 8127
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 149503
  destination := 8191
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 525311
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 526335
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 541695
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 542719
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 656383
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 657407
  destination := 8191
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 672767
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673791
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1049599
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1050623
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1065983
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1067007
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1180671
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1181695
  destination := 8191
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1197055
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1198079
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1573887
  destination := 8127
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1574911
  destination := 8191
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1590271
  destination := 16319
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1591295
  destination := 16383
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1704959
  destination := 16319
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1705983
  destination := 16383
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1721343
  destination := 32703
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1722367
  destination := 32767
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 17375
  destination := 3963
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18399
  destination := 3967
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 148447
  destination := 8125
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149471
  destination := 8127
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 541663
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542687
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 672735
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 673759
  destination := 16319
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1065951
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1066975
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1197023
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198047
  destination := 16319
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1590239
  destination := 16317
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591263
  destination := 16319
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1721311
  destination := 32701
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722335
  destination := 32703
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 525279
  destination := 3963
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526303
  destination := 3967
  witness := ⟨#[1, 0, 5, 4, 2, 6, 3], #[1, 0, 4, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 656351
  destination := 8125
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 657375
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1573855
  destination := 8125
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1574879
  destination := 8127
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1704927
  destination := 16317
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1705951
  destination := 16319
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove152 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (124915) 8388608, #[(⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04491, maskMove0), (EN.Certificate.SharedKeys.v16125, maskMove1), (EN.Certificate.SharedKeys.v16139, maskMove2), (EN.Certificate.SharedKeys.v17603, maskMove3), (EN.Certificate.SharedKeys.v17645, maskMove4), (EN.Certificate.SharedKeys.v17612, maskMove5), (EN.Certificate.SharedKeys.v17645, maskMove6), (EN.Certificate.SharedKeys.v20737, maskMove7), (EN.Certificate.SharedKeys.v20795, maskMove8), (EN.Certificate.SharedKeys.v17614, maskMove9), (EN.Certificate.SharedKeys.v17650, maskMove10), (EN.Certificate.SharedKeys.v20738, maskMove11), (EN.Certificate.SharedKeys.v20796, maskMove12), (EN.Certificate.SharedKeys.v20743, maskMove13), (EN.Certificate.SharedKeys.v20796, maskMove14), (EN.Certificate.SharedKeys.v21460, maskMove15), (EN.Certificate.SharedKeys.v21513, maskMove16), (EN.Certificate.SharedKeys.v17614, maskMove17), (EN.Certificate.SharedKeys.v17650, maskMove18), (EN.Certificate.SharedKeys.v20738, maskMove19), (EN.Certificate.SharedKeys.v20796, maskMove20), (EN.Certificate.SharedKeys.v20743, maskMove21), (EN.Certificate.SharedKeys.v20796, maskMove22), (EN.Certificate.SharedKeys.v21460, maskMove23), (EN.Certificate.SharedKeys.v21513, maskMove24), (EN.Certificate.SharedKeys.v20745, maskMove25), (EN.Certificate.SharedKeys.v20802, maskMove26), (EN.Certificate.SharedKeys.v21461, maskMove27), (EN.Certificate.SharedKeys.v21514, maskMove28), (EN.Certificate.SharedKeys.v21465, maskMove29), (EN.Certificate.SharedKeys.v21514, maskMove30), (EN.Certificate.SharedKeys.v21545, maskMove31), (EN.Certificate.SharedKeys.v21557, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-28855) 4194304, #[(⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04490, maskMove0), (EN.Certificate.SharedKeys.v17534, maskMove33), (EN.Certificate.SharedKeys.v17603, maskMove3), (EN.Certificate.SharedKeys.v17612, maskMove34), (EN.Certificate.SharedKeys.v17645, maskMove4), (EN.Certificate.SharedKeys.v20679, maskMove35), (EN.Certificate.SharedKeys.v20737, maskMove7), (EN.Certificate.SharedKeys.v20737, maskMove36), (EN.Certificate.SharedKeys.v20795, maskMove8), (EN.Certificate.SharedKeys.v20680, maskMove37), (EN.Certificate.SharedKeys.v20738, maskMove11), (EN.Certificate.SharedKeys.v20743, maskMove38), (EN.Certificate.SharedKeys.v20796, maskMove12), (EN.Certificate.SharedKeys.v21407, maskMove39), (EN.Certificate.SharedKeys.v21460, maskMove15), (EN.Certificate.SharedKeys.v21460, maskMove40), (EN.Certificate.SharedKeys.v21513, maskMove16), (EN.Certificate.SharedKeys.v20680, maskMove41), (EN.Certificate.SharedKeys.v20738, maskMove19), (EN.Certificate.SharedKeys.v20743, maskMove42), (EN.Certificate.SharedKeys.v20796, maskMove20), (EN.Certificate.SharedKeys.v21407, maskMove43), (EN.Certificate.SharedKeys.v21460, maskMove23), (EN.Certificate.SharedKeys.v21460, maskMove44), (EN.Certificate.SharedKeys.v21513, maskMove24), (EN.Certificate.SharedKeys.v21408, maskMove45), (EN.Certificate.SharedKeys.v21461, maskMove27), (EN.Certificate.SharedKeys.v21465, maskMove46), (EN.Certificate.SharedKeys.v21514, maskMove28), (EN.Certificate.SharedKeys.v21532, maskMove47), (EN.Certificate.SharedKeys.v21545, maskMove31), (EN.Certificate.SharedKeys.v21545, maskMove48), (EN.Certificate.SharedKeys.v21557, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-28855) 4194304, #[(⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04490, maskMove0), (EN.Certificate.SharedKeys.v17534, maskMove33), (EN.Certificate.SharedKeys.v17603, maskMove3), (EN.Certificate.SharedKeys.v17612, maskMove34), (EN.Certificate.SharedKeys.v17645, maskMove4), (EN.Certificate.SharedKeys.v20679, maskMove35), (EN.Certificate.SharedKeys.v20737, maskMove7), (EN.Certificate.SharedKeys.v20737, maskMove36), (EN.Certificate.SharedKeys.v20795, maskMove8), (EN.Certificate.SharedKeys.v20680, maskMove37), (EN.Certificate.SharedKeys.v20738, maskMove11), (EN.Certificate.SharedKeys.v20743, maskMove38), (EN.Certificate.SharedKeys.v20796, maskMove12), (EN.Certificate.SharedKeys.v21407, maskMove39), (EN.Certificate.SharedKeys.v21460, maskMove15), (EN.Certificate.SharedKeys.v21460, maskMove40), (EN.Certificate.SharedKeys.v21513, maskMove16), (EN.Certificate.SharedKeys.v20680, maskMove41), (EN.Certificate.SharedKeys.v20738, maskMove19), (EN.Certificate.SharedKeys.v20743, maskMove42), (EN.Certificate.SharedKeys.v20796, maskMove20), (EN.Certificate.SharedKeys.v21407, maskMove43), (EN.Certificate.SharedKeys.v21460, maskMove23), (EN.Certificate.SharedKeys.v21460, maskMove44), (EN.Certificate.SharedKeys.v21513, maskMove24), (EN.Certificate.SharedKeys.v21408, maskMove45), (EN.Certificate.SharedKeys.v21461, maskMove27), (EN.Certificate.SharedKeys.v21465, maskMove46), (EN.Certificate.SharedKeys.v21514, maskMove28), (EN.Certificate.SharedKeys.v21532, maskMove47), (EN.Certificate.SharedKeys.v21545, maskMove31), (EN.Certificate.SharedKeys.v21545, maskMove48), (EN.Certificate.SharedKeys.v21557, maskMove32)]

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
  replayPatternAt 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-111139) 2097152, #[(⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04489, maskMove49), (EN.Certificate.SharedKeys.v17539, maskMove50), (EN.Certificate.SharedKeys.v17614, maskMove9), (EN.Certificate.SharedKeys.v17614, maskMove51), (EN.Certificate.SharedKeys.v17650, maskMove10), (EN.Certificate.SharedKeys.v20680, maskMove37), (EN.Certificate.SharedKeys.v20738, maskMove11), (EN.Certificate.SharedKeys.v20743, maskMove38), (EN.Certificate.SharedKeys.v20796, maskMove12), (EN.Certificate.SharedKeys.v20680, maskMove52), (EN.Certificate.SharedKeys.v20743, maskMove13), (EN.Certificate.SharedKeys.v20738, maskMove53), (EN.Certificate.SharedKeys.v20796, maskMove14), (EN.Certificate.SharedKeys.v21407, maskMove39), (EN.Certificate.SharedKeys.v21460, maskMove15), (EN.Certificate.SharedKeys.v21460, maskMove40), (EN.Certificate.SharedKeys.v21513, maskMove16), (EN.Certificate.SharedKeys.v20686, maskMove54), (EN.Certificate.SharedKeys.v20745, maskMove25), (EN.Certificate.SharedKeys.v20745, maskMove55), (EN.Certificate.SharedKeys.v20802, maskMove26), (EN.Certificate.SharedKeys.v21408, maskMove45), (EN.Certificate.SharedKeys.v21461, maskMove27), (EN.Certificate.SharedKeys.v21465, maskMove46), (EN.Certificate.SharedKeys.v21514, maskMove28), (EN.Certificate.SharedKeys.v21408, maskMove56), (EN.Certificate.SharedKeys.v21465, maskMove29), (EN.Certificate.SharedKeys.v21461, maskMove57), (EN.Certificate.SharedKeys.v21514, maskMove30), (EN.Certificate.SharedKeys.v21532, maskMove47), (EN.Certificate.SharedKeys.v21545, maskMove31), (EN.Certificate.SharedKeys.v21545, maskMove48), (EN.Certificate.SharedKeys.v21557, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-111139) 2097152, #[(⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2501361) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00401, maskMove58), (EN.Certificate.SharedKeys.v01847, maskMove59), (EN.Certificate.SharedKeys.v02430, maskMove60), (EN.Certificate.SharedKeys.v02625, maskMove61), (EN.Certificate.SharedKeys.v02929, maskMove62), (EN.Certificate.SharedKeys.v02625, maskMove63), (EN.Certificate.SharedKeys.v02929, maskMove64), (EN.Certificate.SharedKeys.v03220, maskMove65), (EN.Certificate.SharedKeys.v03466, maskMove66)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-362779) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00413, maskMove58), (EN.Certificate.SharedKeys.v00946, maskMove67), (EN.Certificate.SharedKeys.v01622, maskMove68), (EN.Certificate.SharedKeys.v01622, maskMove69), (EN.Certificate.SharedKeys.v02363, maskMove70), (EN.Certificate.SharedKeys.v02430, maskMove60), (EN.Certificate.SharedKeys.v02929, maskMove62), (EN.Certificate.SharedKeys.v02929, maskMove64), (EN.Certificate.SharedKeys.v03466, maskMove66)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1290585) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00404, maskMove71), (EN.Certificate.SharedKeys.v01240, maskMove72), (EN.Certificate.SharedKeys.v01622, maskMove68), (EN.Certificate.SharedKeys.v02151, maskMove73), (EN.Certificate.SharedKeys.v02363, maskMove70), (EN.Certificate.SharedKeys.v02625, maskMove61), (EN.Certificate.SharedKeys.v02929, maskMove62), (EN.Certificate.SharedKeys.v03220, maskMove65), (EN.Certificate.SharedKeys.v03466, maskMove66)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (1290585) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1639277) 67108864, #[(⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01847, maskMove74), (EN.Certificate.SharedKeys.v04496, maskMove75), (EN.Certificate.SharedKeys.v06074, maskMove76), (EN.Certificate.SharedKeys.v06213, maskMove77), (EN.Certificate.SharedKeys.v08662, maskMove78), (EN.Certificate.SharedKeys.v06213, maskMove79), (EN.Certificate.SharedKeys.v08662, maskMove80), (EN.Certificate.SharedKeys.v09093, maskMove81), (EN.Certificate.SharedKeys.v12024, maskMove82), (EN.Certificate.SharedKeys.v12321, maskMove83), (EN.Certificate.SharedKeys.v12376, maskMove84), (EN.Certificate.SharedKeys.v12547, maskMove85), (EN.Certificate.SharedKeys.v12674, maskMove86), (EN.Certificate.SharedKeys.v12547, maskMove87), (EN.Certificate.SharedKeys.v12674, maskMove88), (EN.Certificate.SharedKeys.v12964, maskMove89), (EN.Certificate.SharedKeys.v13323, maskMove90)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-911541) 33554432, #[(⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01846, maskMove74), (EN.Certificate.SharedKeys.v04755, maskMove91), (EN.Certificate.SharedKeys.v06074, maskMove76), (EN.Certificate.SharedKeys.v07132, maskMove92), (EN.Certificate.SharedKeys.v08662, maskMove78), (EN.Certificate.SharedKeys.v07132, maskMove93), (EN.Certificate.SharedKeys.v08662, maskMove80), (EN.Certificate.SharedKeys.v11947, maskMove94), (EN.Certificate.SharedKeys.v12024, maskMove82), (EN.Certificate.SharedKeys.v07248, maskMove95), (EN.Certificate.SharedKeys.v12376, maskMove84), (EN.Certificate.SharedKeys.v09906, maskMove96), (EN.Certificate.SharedKeys.v12674, maskMove86), (EN.Certificate.SharedKeys.v09906, maskMove97), (EN.Certificate.SharedKeys.v12674, maskMove88), (EN.Certificate.SharedKeys.v13106, maskMove98), (EN.Certificate.SharedKeys.v13323, maskMove90)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-166877) 8388608, #[(⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01845, maskMove99), (EN.Certificate.SharedKeys.v05176, maskMove100), (EN.Certificate.SharedKeys.v06213, maskMove77), (EN.Certificate.SharedKeys.v07132, maskMove92), (EN.Certificate.SharedKeys.v08662, maskMove78), (EN.Certificate.SharedKeys.v08543, maskMove101), (EN.Certificate.SharedKeys.v09093, maskMove81), (EN.Certificate.SharedKeys.v11947, maskMove94), (EN.Certificate.SharedKeys.v12024, maskMove82), (EN.Certificate.SharedKeys.v09536, maskMove102), (EN.Certificate.SharedKeys.v12547, maskMove85), (EN.Certificate.SharedKeys.v09906, maskMove96), (EN.Certificate.SharedKeys.v12674, maskMove86), (EN.Certificate.SharedKeys.v12797, maskMove103), (EN.Certificate.SharedKeys.v12964, maskMove89), (EN.Certificate.SharedKeys.v13106, maskMove98), (EN.Certificate.SharedKeys.v13323, maskMove90)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-166877) 8388608, #[(⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2488825) 67108864, #[(⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01844, maskMove74), (EN.Certificate.SharedKeys.v06053, maskMove104), (EN.Certificate.SharedKeys.v12321, maskMove83), (EN.Certificate.SharedKeys.v07248, maskMove95), (EN.Certificate.SharedKeys.v12376, maskMove84), (EN.Certificate.SharedKeys.v09536, maskMove102), (EN.Certificate.SharedKeys.v12547, maskMove85), (EN.Certificate.SharedKeys.v09906, maskMove96), (EN.Certificate.SharedKeys.v12674, maskMove86), (EN.Certificate.SharedKeys.v09536, maskMove105), (EN.Certificate.SharedKeys.v12547, maskMove87), (EN.Certificate.SharedKeys.v09906, maskMove97), (EN.Certificate.SharedKeys.v12674, maskMove88), (EN.Certificate.SharedKeys.v12797, maskMove103), (EN.Certificate.SharedKeys.v12964, maskMove89), (EN.Certificate.SharedKeys.v13106, maskMove98), (EN.Certificate.SharedKeys.v13323, maskMove90)]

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
  replayPatternAt 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-71849) 33554432, #[(⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04496, maskMove75), (EN.Certificate.SharedKeys.v16140, maskMove106), (EN.Certificate.SharedKeys.v16527, maskMove107), (EN.Certificate.SharedKeys.v16550, maskMove108), (EN.Certificate.SharedKeys.v17786, maskMove109), (EN.Certificate.SharedKeys.v16550, maskMove110), (EN.Certificate.SharedKeys.v17786, maskMove111), (EN.Certificate.SharedKeys.v17851, maskMove112), (EN.Certificate.SharedKeys.v21572, maskMove113), (EN.Certificate.SharedKeys.v21692, maskMove114), (EN.Certificate.SharedKeys.v22116, maskMove115), (EN.Certificate.SharedKeys.v22190, maskMove116), (EN.Certificate.SharedKeys.v22764, maskMove117), (EN.Certificate.SharedKeys.v22190, maskMove118), (EN.Certificate.SharedKeys.v22764, maskMove119), (EN.Certificate.SharedKeys.v22924, maskMove120), (EN.Certificate.SharedKeys.v23289, maskMove121), (EN.Certificate.SharedKeys.v21692, maskMove122), (EN.Certificate.SharedKeys.v22116, maskMove123), (EN.Certificate.SharedKeys.v22190, maskMove124), (EN.Certificate.SharedKeys.v22764, maskMove125), (EN.Certificate.SharedKeys.v22190, maskMove126), (EN.Certificate.SharedKeys.v22764, maskMove127), (EN.Certificate.SharedKeys.v22924, maskMove128), (EN.Certificate.SharedKeys.v23289, maskMove129), (EN.Certificate.SharedKeys.v23507, maskMove130), (EN.Certificate.SharedKeys.v23632, maskMove131), (EN.Certificate.SharedKeys.v23671, maskMove132), (EN.Certificate.SharedKeys.v23760, maskMove133), (EN.Certificate.SharedKeys.v23671, maskMove134), (EN.Certificate.SharedKeys.v23760, maskMove135), (EN.Certificate.SharedKeys.v23825, maskMove136), (EN.Certificate.SharedKeys.v23901, maskMove137)]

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
  replayPatternAt 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-38045) 524288, #[(⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04495, maskMove75), (EN.Certificate.SharedKeys.v16398, maskMove138), (EN.Certificate.SharedKeys.v16527, maskMove107), (EN.Certificate.SharedKeys.v17732, maskMove139), (EN.Certificate.SharedKeys.v17786, maskMove109), (EN.Certificate.SharedKeys.v17732, maskMove140), (EN.Certificate.SharedKeys.v17786, maskMove111), (EN.Certificate.SharedKeys.v21558, maskMove141), (EN.Certificate.SharedKeys.v21572, maskMove113), (EN.Certificate.SharedKeys.v22079, maskMove142), (EN.Certificate.SharedKeys.v22116, maskMove115), (EN.Certificate.SharedKeys.v22709, maskMove143), (EN.Certificate.SharedKeys.v22764, maskMove117), (EN.Certificate.SharedKeys.v22709, maskMove144), (EN.Certificate.SharedKeys.v22764, maskMove119), (EN.Certificate.SharedKeys.v23241, maskMove145), (EN.Certificate.SharedKeys.v23289, maskMove121), (EN.Certificate.SharedKeys.v22079, maskMove146), (EN.Certificate.SharedKeys.v22116, maskMove123), (EN.Certificate.SharedKeys.v22709, maskMove147), (EN.Certificate.SharedKeys.v22764, maskMove125), (EN.Certificate.SharedKeys.v22709, maskMove148), (EN.Certificate.SharedKeys.v22764, maskMove127), (EN.Certificate.SharedKeys.v23241, maskMove149), (EN.Certificate.SharedKeys.v23289, maskMove129), (EN.Certificate.SharedKeys.v23611, maskMove150), (EN.Certificate.SharedKeys.v23632, maskMove131), (EN.Certificate.SharedKeys.v23712, maskMove151), (EN.Certificate.SharedKeys.v23760, maskMove133), (EN.Certificate.SharedKeys.v23712, maskMove152), (EN.Certificate.SharedKeys.v23760, maskMove135), (EN.Certificate.SharedKeys.v23859, maskMove153), (EN.Certificate.SharedKeys.v23901, maskMove137)]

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

end EN.Certificate.ReplayDegreeRows.Rows03312
end
