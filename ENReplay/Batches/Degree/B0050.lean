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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 495
  destination := 255
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2543
  destination := 959
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2559
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8687
  destination := 959
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 8703
  destination := 1023
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10735
  destination := 2015
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10751
  destination := 2047
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 16895
  destination := 1023
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 18927
  destination := 2015
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 18943
  destination := 2047
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25071
  destination := 2015
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27135
  destination := 4095
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2303
  destination := 959
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8447
  destination := 959
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10495
  destination := 2015
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 16639
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 18687
  destination := 2015
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24831
  destination := 2015
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26879
  destination := 4063
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 2287
  destination := 955
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10479
  destination := 2013
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18671
  destination := 2013
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 26863
  destination := 4061
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8431
  destination := 955
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 131551
  destination := 2939
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 495
  destination := 255
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8703
  destination := 1023
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10735
  destination := 2015
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 8431
  destination := 955
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-163723) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04407, maskMove0), (EN.Certificate.SharedKeys.v17471, maskMove1), (EN.Certificate.SharedKeys.v17504, maskMove2), (EN.Certificate.SharedKeys.v17558, maskMove3), (EN.Certificate.SharedKeys.v17606, maskMove4), (EN.Certificate.SharedKeys.v20245, maskMove5), (EN.Certificate.SharedKeys.v20332, maskMove6), (EN.Certificate.SharedKeys.v20512, maskMove7), (EN.Certificate.SharedKeys.v20618, maskMove8), (EN.Certificate.SharedKeys.v20252, maskMove9), (EN.Certificate.SharedKeys.v20339, maskMove10), (EN.Certificate.SharedKeys.v20520, maskMove11), (EN.Certificate.SharedKeys.v20626, maskMove12), (EN.Certificate.SharedKeys.v21197, maskMove13), (EN.Certificate.SharedKeys.v21240, maskMove14), (EN.Certificate.SharedKeys.v21311, maskMove15), (EN.Certificate.SharedKeys.v21363, maskMove16), (EN.Certificate.SharedKeys.v20252, maskMove17), (EN.Certificate.SharedKeys.v20339, maskMove18), (EN.Certificate.SharedKeys.v20520, maskMove19), (EN.Certificate.SharedKeys.v20626, maskMove20), (EN.Certificate.SharedKeys.v21197, maskMove21), (EN.Certificate.SharedKeys.v21240, maskMove22), (EN.Certificate.SharedKeys.v21311, maskMove23), (EN.Certificate.SharedKeys.v21363, maskMove24), (EN.Certificate.SharedKeys.v21206, maskMove25), (EN.Certificate.SharedKeys.v21245, maskMove26), (EN.Certificate.SharedKeys.v21321, maskMove27), (EN.Certificate.SharedKeys.v21369, maskMove28), (EN.Certificate.SharedKeys.v21424, maskMove29), (EN.Certificate.SharedKeys.v21458, maskMove30), (EN.Certificate.SharedKeys.v21486, maskMove31), (EN.Certificate.SharedKeys.v21511, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-868909) 67108864, #[(⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01817, maskMove33), (EN.Certificate.SharedKeys.v04417, maskMove34), (EN.Certificate.SharedKeys.v04487, maskMove35), (EN.Certificate.SharedKeys.v07935, maskMove36), (EN.Certificate.SharedKeys.v08179, maskMove37), (EN.Certificate.SharedKeys.v08007, maskMove38), (EN.Certificate.SharedKeys.v08212, maskMove39), (EN.Certificate.SharedKeys.v11366, maskMove40), (EN.Certificate.SharedKeys.v11705, maskMove41), (EN.Certificate.SharedKeys.v08007, maskMove42), (EN.Certificate.SharedKeys.v08212, maskMove43), (EN.Certificate.SharedKeys.v11366, maskMove44), (EN.Certificate.SharedKeys.v11705, maskMove45), (EN.Certificate.SharedKeys.v11413, maskMove46), (EN.Certificate.SharedKeys.v11742, maskMove47), (EN.Certificate.SharedKeys.v11874, maskMove48), (EN.Certificate.SharedKeys.v11937, maskMove49)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-659355) 16777216, #[(⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01818, maskMove33), (EN.Certificate.SharedKeys.v04416, maskMove0), (EN.Certificate.SharedKeys.v04487, maskMove35), (EN.Certificate.SharedKeys.v07934, maskMove50), (EN.Certificate.SharedKeys.v08179, maskMove37), (EN.Certificate.SharedKeys.v08006, maskMove51), (EN.Certificate.SharedKeys.v08212, maskMove39), (EN.Certificate.SharedKeys.v11365, maskMove52), (EN.Certificate.SharedKeys.v11705, maskMove41), (EN.Certificate.SharedKeys.v08006, maskMove53), (EN.Certificate.SharedKeys.v08212, maskMove43), (EN.Certificate.SharedKeys.v11365, maskMove54), (EN.Certificate.SharedKeys.v11705, maskMove45), (EN.Certificate.SharedKeys.v11412, maskMove55), (EN.Certificate.SharedKeys.v11742, maskMove47), (EN.Certificate.SharedKeys.v11873, maskMove56), (EN.Certificate.SharedKeys.v11937, maskMove49)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-111349) 8388608, #[(⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01816, maskMove33), (EN.Certificate.SharedKeys.v07514, maskMove57), (EN.Certificate.SharedKeys.v07934, maskMove50), (EN.Certificate.SharedKeys.v07935, maskMove36), (EN.Certificate.SharedKeys.v08179, maskMove37), (EN.Certificate.SharedKeys.v11020, maskMove58), (EN.Certificate.SharedKeys.v11365, maskMove52), (EN.Certificate.SharedKeys.v11366, maskMove40), (EN.Certificate.SharedKeys.v11705, maskMove41), (EN.Certificate.SharedKeys.v11020, maskMove59), (EN.Certificate.SharedKeys.v11365, maskMove54), (EN.Certificate.SharedKeys.v11366, maskMove44), (EN.Certificate.SharedKeys.v11705, maskMove45), (EN.Certificate.SharedKeys.v11803, maskMove60), (EN.Certificate.SharedKeys.v11873, maskMove56), (EN.Certificate.SharedKeys.v11874, maskMove48), (EN.Certificate.SharedKeys.v11937, maskMove49)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-135363) 8388608, #[(⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01815, maskMove61), (EN.Certificate.SharedKeys.v07546, maskMove62), (EN.Certificate.SharedKeys.v08006, maskMove51), (EN.Certificate.SharedKeys.v08007, maskMove38), (EN.Certificate.SharedKeys.v08212, maskMove39), (EN.Certificate.SharedKeys.v11020, maskMove58), (EN.Certificate.SharedKeys.v11365, maskMove52), (EN.Certificate.SharedKeys.v11366, maskMove40), (EN.Certificate.SharedKeys.v11705, maskMove41), (EN.Certificate.SharedKeys.v11057, maskMove63), (EN.Certificate.SharedKeys.v11412, maskMove55), (EN.Certificate.SharedKeys.v11413, maskMove46), (EN.Certificate.SharedKeys.v11742, maskMove47), (EN.Certificate.SharedKeys.v11803, maskMove60), (EN.Certificate.SharedKeys.v11873, maskMove56), (EN.Certificate.SharedKeys.v11874, maskMove48), (EN.Certificate.SharedKeys.v11937, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-135363) 8388608, #[(⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (455089) 67108864, #[(⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04417, maskMove0), (EN.Certificate.SharedKeys.v16082, maskMove64), (EN.Certificate.SharedKeys.v16124, maskMove65), (EN.Certificate.SharedKeys.v17209, maskMove66), (EN.Certificate.SharedKeys.v17429, maskMove67), (EN.Certificate.SharedKeys.v17222, maskMove68), (EN.Certificate.SharedKeys.v17437, maskMove69), (EN.Certificate.SharedKeys.v19312, maskMove70), (EN.Certificate.SharedKeys.v19866, maskMove71), (EN.Certificate.SharedKeys.v17222, maskMove72), (EN.Certificate.SharedKeys.v17437, maskMove73), (EN.Certificate.SharedKeys.v19312, maskMove74), (EN.Certificate.SharedKeys.v19866, maskMove75), (EN.Certificate.SharedKeys.v19320, maskMove76), (EN.Certificate.SharedKeys.v19875, maskMove77), (EN.Certificate.SharedKeys.v20923, maskMove78), (EN.Certificate.SharedKeys.v21079, maskMove79), (EN.Certificate.SharedKeys.v17509, maskMove2), (EN.Certificate.SharedKeys.v17613, maskMove4), (EN.Certificate.SharedKeys.v20334, maskMove6), (EN.Certificate.SharedKeys.v20621, maskMove8), (EN.Certificate.SharedKeys.v20347, maskMove10), (EN.Certificate.SharedKeys.v20636, maskMove12), (EN.Certificate.SharedKeys.v21241, maskMove14), (EN.Certificate.SharedKeys.v21365, maskMove16), (EN.Certificate.SharedKeys.v20347, maskMove18), (EN.Certificate.SharedKeys.v20636, maskMove20), (EN.Certificate.SharedKeys.v21241, maskMove22), (EN.Certificate.SharedKeys.v21365, maskMove24), (EN.Certificate.SharedKeys.v21249, maskMove80), (EN.Certificate.SharedKeys.v21374, maskMove81), (EN.Certificate.SharedKeys.v21462, maskMove30), (EN.Certificate.SharedKeys.v21515, maskMove32)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1112327) 67108864, #[(⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04416, maskMove0), (EN.Certificate.SharedKeys.v16103, maskMove82), (EN.Certificate.SharedKeys.v16124, maskMove65), (EN.Certificate.SharedKeys.v17363, maskMove83), (EN.Certificate.SharedKeys.v17429, maskMove67), (EN.Certificate.SharedKeys.v17372, maskMove84), (EN.Certificate.SharedKeys.v17437, maskMove69), (EN.Certificate.SharedKeys.v19773, maskMove85), (EN.Certificate.SharedKeys.v19866, maskMove71), (EN.Certificate.SharedKeys.v17372, maskMove86), (EN.Certificate.SharedKeys.v17437, maskMove73), (EN.Certificate.SharedKeys.v19773, maskMove87), (EN.Certificate.SharedKeys.v19866, maskMove75), (EN.Certificate.SharedKeys.v19782, maskMove88), (EN.Certificate.SharedKeys.v19875, maskMove77), (EN.Certificate.SharedKeys.v21051, maskMove89), (EN.Certificate.SharedKeys.v21079, maskMove79), (EN.Certificate.SharedKeys.v17564, maskMove3), (EN.Certificate.SharedKeys.v17613, maskMove4), (EN.Certificate.SharedKeys.v20515, maskMove7), (EN.Certificate.SharedKeys.v20621, maskMove8), (EN.Certificate.SharedKeys.v20530, maskMove11), (EN.Certificate.SharedKeys.v20636, maskMove12), (EN.Certificate.SharedKeys.v21314, maskMove15), (EN.Certificate.SharedKeys.v21365, maskMove16), (EN.Certificate.SharedKeys.v20530, maskMove19), (EN.Certificate.SharedKeys.v20636, maskMove20), (EN.Certificate.SharedKeys.v21314, maskMove23), (EN.Certificate.SharedKeys.v21365, maskMove24), (EN.Certificate.SharedKeys.v21330, maskMove27), (EN.Certificate.SharedKeys.v21374, maskMove81), (EN.Certificate.SharedKeys.v21490, maskMove31), (EN.Certificate.SharedKeys.v21515, maskMove32)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-927251) 67108864, #[(⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04415, maskMove0), (EN.Certificate.SharedKeys.v17090, maskMove90), (EN.Certificate.SharedKeys.v17209, maskMove66), (EN.Certificate.SharedKeys.v17363, maskMove83), (EN.Certificate.SharedKeys.v17429, maskMove67), (EN.Certificate.SharedKeys.v19236, maskMove91), (EN.Certificate.SharedKeys.v19312, maskMove70), (EN.Certificate.SharedKeys.v19773, maskMove85), (EN.Certificate.SharedKeys.v19866, maskMove71), (EN.Certificate.SharedKeys.v19236, maskMove92), (EN.Certificate.SharedKeys.v19312, maskMove74), (EN.Certificate.SharedKeys.v19773, maskMove87), (EN.Certificate.SharedKeys.v19866, maskMove75), (EN.Certificate.SharedKeys.v20901, maskMove93), (EN.Certificate.SharedKeys.v20923, maskMove78), (EN.Certificate.SharedKeys.v21051, maskMove89), (EN.Certificate.SharedKeys.v21079, maskMove79), (EN.Certificate.SharedKeys.v20247, maskMove5), (EN.Certificate.SharedKeys.v20334, maskMove6), (EN.Certificate.SharedKeys.v20515, maskMove7), (EN.Certificate.SharedKeys.v20621, maskMove8), (EN.Certificate.SharedKeys.v21199, maskMove13), (EN.Certificate.SharedKeys.v21241, maskMove14), (EN.Certificate.SharedKeys.v21314, maskMove15), (EN.Certificate.SharedKeys.v21365, maskMove16), (EN.Certificate.SharedKeys.v21199, maskMove21), (EN.Certificate.SharedKeys.v21241, maskMove22), (EN.Certificate.SharedKeys.v21314, maskMove23), (EN.Certificate.SharedKeys.v21365, maskMove24), (EN.Certificate.SharedKeys.v21428, maskMove29), (EN.Certificate.SharedKeys.v21462, maskMove30), (EN.Certificate.SharedKeys.v21490, maskMove31), (EN.Certificate.SharedKeys.v21515, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-270115) 16777216, #[(⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04414, maskMove94), (EN.Certificate.SharedKeys.v17097, maskMove95), (EN.Certificate.SharedKeys.v17222, maskMove68), (EN.Certificate.SharedKeys.v17372, maskMove84), (EN.Certificate.SharedKeys.v17437, maskMove69), (EN.Certificate.SharedKeys.v19236, maskMove91), (EN.Certificate.SharedKeys.v19312, maskMove70), (EN.Certificate.SharedKeys.v19773, maskMove85), (EN.Certificate.SharedKeys.v19866, maskMove71), (EN.Certificate.SharedKeys.v19244, maskMove96), (EN.Certificate.SharedKeys.v19320, maskMove76), (EN.Certificate.SharedKeys.v19782, maskMove88), (EN.Certificate.SharedKeys.v19875, maskMove77), (EN.Certificate.SharedKeys.v20901, maskMove93), (EN.Certificate.SharedKeys.v20923, maskMove78), (EN.Certificate.SharedKeys.v21051, maskMove89), (EN.Certificate.SharedKeys.v21079, maskMove79), (EN.Certificate.SharedKeys.v20260, maskMove9), (EN.Certificate.SharedKeys.v20347, maskMove10), (EN.Certificate.SharedKeys.v20530, maskMove11), (EN.Certificate.SharedKeys.v20636, maskMove12), (EN.Certificate.SharedKeys.v21199, maskMove13), (EN.Certificate.SharedKeys.v21241, maskMove14), (EN.Certificate.SharedKeys.v21314, maskMove15), (EN.Certificate.SharedKeys.v21365, maskMove16), (EN.Certificate.SharedKeys.v21213, maskMove25), (EN.Certificate.SharedKeys.v21249, maskMove80), (EN.Certificate.SharedKeys.v21330, maskMove27), (EN.Certificate.SharedKeys.v21374, maskMove81), (EN.Certificate.SharedKeys.v21428, maskMove29), (EN.Certificate.SharedKeys.v21462, maskMove30), (EN.Certificate.SharedKeys.v21490, maskMove31), (EN.Certificate.SharedKeys.v21515, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-270115) 16777216, #[(⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (846433) 33554432, #[(⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04413, maskMove0), (EN.Certificate.SharedKeys.v17476, maskMove1), (EN.Certificate.SharedKeys.v17509, maskMove2), (EN.Certificate.SharedKeys.v17564, maskMove3), (EN.Certificate.SharedKeys.v17613, maskMove4), (EN.Certificate.SharedKeys.v20247, maskMove5), (EN.Certificate.SharedKeys.v20334, maskMove6), (EN.Certificate.SharedKeys.v20515, maskMove7), (EN.Certificate.SharedKeys.v20621, maskMove8), (EN.Certificate.SharedKeys.v20260, maskMove9), (EN.Certificate.SharedKeys.v20347, maskMove10), (EN.Certificate.SharedKeys.v20530, maskMove11), (EN.Certificate.SharedKeys.v20636, maskMove12), (EN.Certificate.SharedKeys.v21199, maskMove13), (EN.Certificate.SharedKeys.v21241, maskMove14), (EN.Certificate.SharedKeys.v21314, maskMove15), (EN.Certificate.SharedKeys.v21365, maskMove16), (EN.Certificate.SharedKeys.v20260, maskMove17), (EN.Certificate.SharedKeys.v20347, maskMove18), (EN.Certificate.SharedKeys.v20530, maskMove19), (EN.Certificate.SharedKeys.v20636, maskMove20), (EN.Certificate.SharedKeys.v21199, maskMove21), (EN.Certificate.SharedKeys.v21241, maskMove22), (EN.Certificate.SharedKeys.v21314, maskMove23), (EN.Certificate.SharedKeys.v21365, maskMove24), (EN.Certificate.SharedKeys.v21213, maskMove25), (EN.Certificate.SharedKeys.v21249, maskMove80), (EN.Certificate.SharedKeys.v21330, maskMove27), (EN.Certificate.SharedKeys.v21374, maskMove81), (EN.Certificate.SharedKeys.v21428, maskMove29), (EN.Certificate.SharedKeys.v21462, maskMove30), (EN.Certificate.SharedKeys.v21490, maskMove31), (EN.Certificate.SharedKeys.v21515, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1940821) 67108864, #[(⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01830, maskMove33), (EN.Certificate.SharedKeys.v04424, maskMove97), (EN.Certificate.SharedKeys.v04491, maskMove35), (EN.Certificate.SharedKeys.v08000, maskMove36), (EN.Certificate.SharedKeys.v08189, maskMove37), (EN.Certificate.SharedKeys.v07942, maskMove38), (EN.Certificate.SharedKeys.v08190, maskMove98), (EN.Certificate.SharedKeys.v11373, maskMove99), (EN.Certificate.SharedKeys.v11710, maskMove41), (EN.Certificate.SharedKeys.v08014, maskMove100), (EN.Certificate.SharedKeys.v08216, maskMove43), (EN.Certificate.SharedKeys.v11407, maskMove44), (EN.Certificate.SharedKeys.v11716, maskMove45), (EN.Certificate.SharedKeys.v11380, maskMove46), (EN.Certificate.SharedKeys.v11717, maskMove101), (EN.Certificate.SharedKeys.v11881, maskMove102), (EN.Certificate.SharedKeys.v11942, maskMove49)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (41041) 33554432, #[(⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01831, maskMove33), (EN.Certificate.SharedKeys.v04423, maskMove0), (EN.Certificate.SharedKeys.v04491, maskMove35), (EN.Certificate.SharedKeys.v07941, maskMove50), (EN.Certificate.SharedKeys.v08189, maskMove37), (EN.Certificate.SharedKeys.v07999, maskMove51), (EN.Certificate.SharedKeys.v08190, maskMove98), (EN.Certificate.SharedKeys.v11372, maskMove52), (EN.Certificate.SharedKeys.v11710, maskMove41), (EN.Certificate.SharedKeys.v08013, maskMove53), (EN.Certificate.SharedKeys.v08216, maskMove43), (EN.Certificate.SharedKeys.v11379, maskMove54), (EN.Certificate.SharedKeys.v11716, maskMove45), (EN.Certificate.SharedKeys.v11406, maskMove55), (EN.Certificate.SharedKeys.v11717, maskMove101), (EN.Certificate.SharedKeys.v11880, maskMove56), (EN.Certificate.SharedKeys.v11942, maskMove49)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-560795) 8388608, #[(⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01828, maskMove33), (EN.Certificate.SharedKeys.v07521, maskMove103), (EN.Certificate.SharedKeys.v07999, maskMove51), (EN.Certificate.SharedKeys.v07942, maskMove38), (EN.Certificate.SharedKeys.v08190, maskMove98), (EN.Certificate.SharedKeys.v11025, maskMove58), (EN.Certificate.SharedKeys.v11372, maskMove52), (EN.Certificate.SharedKeys.v11373, maskMove99), (EN.Certificate.SharedKeys.v11710, maskMove41), (EN.Certificate.SharedKeys.v11032, maskMove104), (EN.Certificate.SharedKeys.v11406, maskMove55), (EN.Certificate.SharedKeys.v11380, maskMove46), (EN.Certificate.SharedKeys.v11717, maskMove101), (EN.Certificate.SharedKeys.v11808, maskMove60), (EN.Certificate.SharedKeys.v11880, maskMove56), (EN.Certificate.SharedKeys.v11881, maskMove102), (EN.Certificate.SharedKeys.v11942, maskMove49)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (226833) 67108864, #[(⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01829, maskMove33), (EN.Certificate.SharedKeys.v07520, maskMove57), (EN.Certificate.SharedKeys.v07941, maskMove50), (EN.Certificate.SharedKeys.v08000, maskMove36), (EN.Certificate.SharedKeys.v08189, maskMove37), (EN.Certificate.SharedKeys.v11025, maskMove58), (EN.Certificate.SharedKeys.v11372, maskMove52), (EN.Certificate.SharedKeys.v11373, maskMove99), (EN.Certificate.SharedKeys.v11710, maskMove41), (EN.Certificate.SharedKeys.v11031, maskMove59), (EN.Certificate.SharedKeys.v11379, maskMove54), (EN.Certificate.SharedKeys.v11407, maskMove44), (EN.Certificate.SharedKeys.v11716, maskMove45), (EN.Certificate.SharedKeys.v11808, maskMove60), (EN.Certificate.SharedKeys.v11880, maskMove56), (EN.Certificate.SharedKeys.v11881, maskMove102), (EN.Certificate.SharedKeys.v11942, maskMove49)]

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

end EN.Certificate.ReplayDegreeRows.Rows03200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 16623
  destination := 955
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 16639
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 16895
  destination := 1023
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 18671
  destination := 2013
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 18687
  destination := 2015
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 18927
  destination := 2015
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 18943
  destination := 2047
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24831
  destination := 2015
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25071
  destination := 2015
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26863
  destination := 4061
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26879
  destination := 4063
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27135
  destination := 4095
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 131551
  destination := 2939
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 524767
  destination := 2939
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1618531) 67108864, #[(⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01827, maskMove0), (EN.Certificate.SharedKeys.v07551, maskMove1), (EN.Certificate.SharedKeys.v08013, maskMove2), (EN.Certificate.SharedKeys.v08014, maskMove3), (EN.Certificate.SharedKeys.v08216, maskMove4), (EN.Certificate.SharedKeys.v11031, maskMove5), (EN.Certificate.SharedKeys.v11379, maskMove6), (EN.Certificate.SharedKeys.v11407, maskMove7), (EN.Certificate.SharedKeys.v11716, maskMove8), (EN.Certificate.SharedKeys.v11032, maskMove9), (EN.Certificate.SharedKeys.v11406, maskMove10), (EN.Certificate.SharedKeys.v11380, maskMove11), (EN.Certificate.SharedKeys.v11717, maskMove12), (EN.Certificate.SharedKeys.v11808, maskMove13), (EN.Certificate.SharedKeys.v11880, maskMove14), (EN.Certificate.SharedKeys.v11881, maskMove15), (EN.Certificate.SharedKeys.v11942, maskMove16)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1148167) 67108864, #[(⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04424, maskMove17), (EN.Certificate.SharedKeys.v16083, maskMove18), (EN.Certificate.SharedKeys.v16125, maskMove19), (EN.Certificate.SharedKeys.v17210, maskMove20), (EN.Certificate.SharedKeys.v17431, maskMove21), (EN.Certificate.SharedKeys.v17221, maskMove22), (EN.Certificate.SharedKeys.v17436, maskMove23), (EN.Certificate.SharedKeys.v19313, maskMove24), (EN.Certificate.SharedKeys.v19867, maskMove25), (EN.Certificate.SharedKeys.v17223, maskMove26), (EN.Certificate.SharedKeys.v17438, maskMove27), (EN.Certificate.SharedKeys.v19314, maskMove28), (EN.Certificate.SharedKeys.v19868, maskMove29), (EN.Certificate.SharedKeys.v19319, maskMove30), (EN.Certificate.SharedKeys.v19874, maskMove31), (EN.Certificate.SharedKeys.v20924, maskMove32), (EN.Certificate.SharedKeys.v21080, maskMove33), (EN.Certificate.SharedKeys.v17510, maskMove34), (EN.Certificate.SharedKeys.v17614, maskMove35), (EN.Certificate.SharedKeys.v20335, maskMove36), (EN.Certificate.SharedKeys.v20622, maskMove37), (EN.Certificate.SharedKeys.v20346, maskMove38), (EN.Certificate.SharedKeys.v20635, maskMove39), (EN.Certificate.SharedKeys.v21242, maskMove40), (EN.Certificate.SharedKeys.v21366, maskMove41), (EN.Certificate.SharedKeys.v20348, maskMove42), (EN.Certificate.SharedKeys.v20637, maskMove43), (EN.Certificate.SharedKeys.v21243, maskMove44), (EN.Certificate.SharedKeys.v21367, maskMove45), (EN.Certificate.SharedKeys.v21248, maskMove46), (EN.Certificate.SharedKeys.v21373, maskMove47), (EN.Certificate.SharedKeys.v21463, maskMove48), (EN.Certificate.SharedKeys.v21516, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1341633) 67108864, #[(⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04423, maskMove17), (EN.Certificate.SharedKeys.v16104, maskMove50), (EN.Certificate.SharedKeys.v16125, maskMove19), (EN.Certificate.SharedKeys.v17365, maskMove51), (EN.Certificate.SharedKeys.v17431, maskMove21), (EN.Certificate.SharedKeys.v17370, maskMove52), (EN.Certificate.SharedKeys.v17436, maskMove23), (EN.Certificate.SharedKeys.v19774, maskMove53), (EN.Certificate.SharedKeys.v19867, maskMove25), (EN.Certificate.SharedKeys.v17373, maskMove54), (EN.Certificate.SharedKeys.v17438, maskMove27), (EN.Certificate.SharedKeys.v19775, maskMove55), (EN.Certificate.SharedKeys.v19868, maskMove29), (EN.Certificate.SharedKeys.v19781, maskMove56), (EN.Certificate.SharedKeys.v19874, maskMove31), (EN.Certificate.SharedKeys.v21052, maskMove57), (EN.Certificate.SharedKeys.v21080, maskMove33), (EN.Certificate.SharedKeys.v17565, maskMove58), (EN.Certificate.SharedKeys.v17614, maskMove35), (EN.Certificate.SharedKeys.v20516, maskMove59), (EN.Certificate.SharedKeys.v20622, maskMove37), (EN.Certificate.SharedKeys.v20529, maskMove60), (EN.Certificate.SharedKeys.v20635, maskMove39), (EN.Certificate.SharedKeys.v21315, maskMove61), (EN.Certificate.SharedKeys.v21366, maskMove41), (EN.Certificate.SharedKeys.v20531, maskMove62), (EN.Certificate.SharedKeys.v20637, maskMove43), (EN.Certificate.SharedKeys.v21316, maskMove63), (EN.Certificate.SharedKeys.v21367, maskMove45), (EN.Certificate.SharedKeys.v21329, maskMove64), (EN.Certificate.SharedKeys.v21373, maskMove47), (EN.Certificate.SharedKeys.v21491, maskMove65), (EN.Certificate.SharedKeys.v21516, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5270931) 67108864, #[(⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04422, maskMove17), (EN.Certificate.SharedKeys.v17091, maskMove66), (EN.Certificate.SharedKeys.v17210, maskMove20), (EN.Certificate.SharedKeys.v17365, maskMove51), (EN.Certificate.SharedKeys.v17431, maskMove21), (EN.Certificate.SharedKeys.v19237, maskMove67), (EN.Certificate.SharedKeys.v19313, maskMove24), (EN.Certificate.SharedKeys.v19774, maskMove53), (EN.Certificate.SharedKeys.v19867, maskMove25), (EN.Certificate.SharedKeys.v19238, maskMove68), (EN.Certificate.SharedKeys.v19314, maskMove28), (EN.Certificate.SharedKeys.v19775, maskMove55), (EN.Certificate.SharedKeys.v19868, maskMove29), (EN.Certificate.SharedKeys.v20902, maskMove69), (EN.Certificate.SharedKeys.v20924, maskMove32), (EN.Certificate.SharedKeys.v21052, maskMove57), (EN.Certificate.SharedKeys.v21080, maskMove33), (EN.Certificate.SharedKeys.v20248, maskMove70), (EN.Certificate.SharedKeys.v20335, maskMove36), (EN.Certificate.SharedKeys.v20516, maskMove59), (EN.Certificate.SharedKeys.v20622, maskMove37), (EN.Certificate.SharedKeys.v21200, maskMove71), (EN.Certificate.SharedKeys.v21242, maskMove40), (EN.Certificate.SharedKeys.v21315, maskMove61), (EN.Certificate.SharedKeys.v21366, maskMove41), (EN.Certificate.SharedKeys.v21201, maskMove72), (EN.Certificate.SharedKeys.v21243, maskMove44), (EN.Certificate.SharedKeys.v21316, maskMove63), (EN.Certificate.SharedKeys.v21367, maskMove45), (EN.Certificate.SharedKeys.v21429, maskMove73), (EN.Certificate.SharedKeys.v21463, maskMove48), (EN.Certificate.SharedKeys.v21491, maskMove65), (EN.Certificate.SharedKeys.v21516, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (22689) 2097152, #[(⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04421, maskMove17), (EN.Certificate.SharedKeys.v17096, maskMove74), (EN.Certificate.SharedKeys.v17221, maskMove22), (EN.Certificate.SharedKeys.v17370, maskMove52), (EN.Certificate.SharedKeys.v17436, maskMove23), (EN.Certificate.SharedKeys.v19237, maskMove67), (EN.Certificate.SharedKeys.v19313, maskMove24), (EN.Certificate.SharedKeys.v19774, maskMove53), (EN.Certificate.SharedKeys.v19867, maskMove25), (EN.Certificate.SharedKeys.v19243, maskMove75), (EN.Certificate.SharedKeys.v19319, maskMove30), (EN.Certificate.SharedKeys.v19781, maskMove56), (EN.Certificate.SharedKeys.v19874, maskMove31), (EN.Certificate.SharedKeys.v20902, maskMove69), (EN.Certificate.SharedKeys.v20924, maskMove32), (EN.Certificate.SharedKeys.v21052, maskMove57), (EN.Certificate.SharedKeys.v21080, maskMove33), (EN.Certificate.SharedKeys.v20259, maskMove76), (EN.Certificate.SharedKeys.v20346, maskMove38), (EN.Certificate.SharedKeys.v20529, maskMove60), (EN.Certificate.SharedKeys.v20635, maskMove39), (EN.Certificate.SharedKeys.v21200, maskMove71), (EN.Certificate.SharedKeys.v21242, maskMove40), (EN.Certificate.SharedKeys.v21315, maskMove61), (EN.Certificate.SharedKeys.v21366, maskMove41), (EN.Certificate.SharedKeys.v21212, maskMove77), (EN.Certificate.SharedKeys.v21248, maskMove46), (EN.Certificate.SharedKeys.v21329, maskMove64), (EN.Certificate.SharedKeys.v21373, maskMove47), (EN.Certificate.SharedKeys.v21429, maskMove73), (EN.Certificate.SharedKeys.v21463, maskMove48), (EN.Certificate.SharedKeys.v21491, maskMove65), (EN.Certificate.SharedKeys.v21516, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3480191) 67108864, #[(⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04420, maskMove17), (EN.Certificate.SharedKeys.v17098, maskMove78), (EN.Certificate.SharedKeys.v17223, maskMove26), (EN.Certificate.SharedKeys.v17373, maskMove54), (EN.Certificate.SharedKeys.v17438, maskMove27), (EN.Certificate.SharedKeys.v19238, maskMove68), (EN.Certificate.SharedKeys.v19314, maskMove28), (EN.Certificate.SharedKeys.v19775, maskMove55), (EN.Certificate.SharedKeys.v19868, maskMove29), (EN.Certificate.SharedKeys.v19243, maskMove75), (EN.Certificate.SharedKeys.v19319, maskMove30), (EN.Certificate.SharedKeys.v19781, maskMove56), (EN.Certificate.SharedKeys.v19874, maskMove31), (EN.Certificate.SharedKeys.v20902, maskMove69), (EN.Certificate.SharedKeys.v20924, maskMove32), (EN.Certificate.SharedKeys.v21052, maskMove57), (EN.Certificate.SharedKeys.v21080, maskMove33), (EN.Certificate.SharedKeys.v20261, maskMove79), (EN.Certificate.SharedKeys.v20348, maskMove42), (EN.Certificate.SharedKeys.v20531, maskMove62), (EN.Certificate.SharedKeys.v20637, maskMove43), (EN.Certificate.SharedKeys.v21201, maskMove72), (EN.Certificate.SharedKeys.v21243, maskMove44), (EN.Certificate.SharedKeys.v21316, maskMove63), (EN.Certificate.SharedKeys.v21367, maskMove45), (EN.Certificate.SharedKeys.v21212, maskMove77), (EN.Certificate.SharedKeys.v21248, maskMove46), (EN.Certificate.SharedKeys.v21329, maskMove64), (EN.Certificate.SharedKeys.v21373, maskMove47), (EN.Certificate.SharedKeys.v21429, maskMove73), (EN.Certificate.SharedKeys.v21463, maskMove48), (EN.Certificate.SharedKeys.v21491, maskMove65), (EN.Certificate.SharedKeys.v21516, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (210097) 33554432, #[(⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04419, maskMove17), (EN.Certificate.SharedKeys.v17477, maskMove80), (EN.Certificate.SharedKeys.v17510, maskMove34), (EN.Certificate.SharedKeys.v17565, maskMove58), (EN.Certificate.SharedKeys.v17614, maskMove35), (EN.Certificate.SharedKeys.v20248, maskMove70), (EN.Certificate.SharedKeys.v20335, maskMove36), (EN.Certificate.SharedKeys.v20516, maskMove59), (EN.Certificate.SharedKeys.v20622, maskMove37), (EN.Certificate.SharedKeys.v20259, maskMove76), (EN.Certificate.SharedKeys.v20346, maskMove38), (EN.Certificate.SharedKeys.v20529, maskMove60), (EN.Certificate.SharedKeys.v20635, maskMove39), (EN.Certificate.SharedKeys.v21200, maskMove71), (EN.Certificate.SharedKeys.v21242, maskMove40), (EN.Certificate.SharedKeys.v21315, maskMove61), (EN.Certificate.SharedKeys.v21366, maskMove41), (EN.Certificate.SharedKeys.v20261, maskMove79), (EN.Certificate.SharedKeys.v20348, maskMove42), (EN.Certificate.SharedKeys.v20531, maskMove62), (EN.Certificate.SharedKeys.v20637, maskMove43), (EN.Certificate.SharedKeys.v21201, maskMove72), (EN.Certificate.SharedKeys.v21243, maskMove44), (EN.Certificate.SharedKeys.v21316, maskMove63), (EN.Certificate.SharedKeys.v21367, maskMove45), (EN.Certificate.SharedKeys.v21212, maskMove77), (EN.Certificate.SharedKeys.v21248, maskMove46), (EN.Certificate.SharedKeys.v21329, maskMove64), (EN.Certificate.SharedKeys.v21373, maskMove47), (EN.Certificate.SharedKeys.v21429, maskMove73), (EN.Certificate.SharedKeys.v21463, maskMove48), (EN.Certificate.SharedKeys.v21491, maskMove65), (EN.Certificate.SharedKeys.v21516, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1856267) 67108864, #[(⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04429, maskMove17), (EN.Certificate.SharedKeys.v16084, maskMove18), (EN.Certificate.SharedKeys.v16126, maskMove19), (EN.Certificate.SharedKeys.v17225, maskMove20), (EN.Certificate.SharedKeys.v17440, maskMove21), (EN.Certificate.SharedKeys.v17225, maskMove22), (EN.Certificate.SharedKeys.v17440, maskMove23), (EN.Certificate.SharedKeys.v19322, maskMove24), (EN.Certificate.SharedKeys.v19877, maskMove25), (EN.Certificate.SharedKeys.v17225, maskMove26), (EN.Certificate.SharedKeys.v17440, maskMove27), (EN.Certificate.SharedKeys.v19322, maskMove28), (EN.Certificate.SharedKeys.v19877, maskMove29), (EN.Certificate.SharedKeys.v19322, maskMove30), (EN.Certificate.SharedKeys.v19877, maskMove31), (EN.Certificate.SharedKeys.v20925, maskMove32), (EN.Certificate.SharedKeys.v21081, maskMove33), (EN.Certificate.SharedKeys.v17502, maskMove34), (EN.Certificate.SharedKeys.v17605, maskMove35), (EN.Certificate.SharedKeys.v20338, maskMove36), (EN.Certificate.SharedKeys.v20625, maskMove37), (EN.Certificate.SharedKeys.v20338, maskMove38), (EN.Certificate.SharedKeys.v20625, maskMove39), (EN.Certificate.SharedKeys.v21244, maskMove40), (EN.Certificate.SharedKeys.v21368, maskMove41), (EN.Certificate.SharedKeys.v20338, maskMove42), (EN.Certificate.SharedKeys.v20625, maskMove43), (EN.Certificate.SharedKeys.v21244, maskMove44), (EN.Certificate.SharedKeys.v21368, maskMove45), (EN.Certificate.SharedKeys.v21244, maskMove81), (EN.Certificate.SharedKeys.v21368, maskMove82), (EN.Certificate.SharedKeys.v21464, maskMove48), (EN.Certificate.SharedKeys.v21517, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-965853) 67108864, #[(⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04428, maskMove17), (EN.Certificate.SharedKeys.v16106, maskMove50), (EN.Certificate.SharedKeys.v16126, maskMove19), (EN.Certificate.SharedKeys.v17375, maskMove51), (EN.Certificate.SharedKeys.v17440, maskMove21), (EN.Certificate.SharedKeys.v17375, maskMove52), (EN.Certificate.SharedKeys.v17440, maskMove23), (EN.Certificate.SharedKeys.v19784, maskMove53), (EN.Certificate.SharedKeys.v19877, maskMove25), (EN.Certificate.SharedKeys.v17375, maskMove54), (EN.Certificate.SharedKeys.v17440, maskMove27), (EN.Certificate.SharedKeys.v19784, maskMove55), (EN.Certificate.SharedKeys.v19877, maskMove29), (EN.Certificate.SharedKeys.v19784, maskMove56), (EN.Certificate.SharedKeys.v19877, maskMove31), (EN.Certificate.SharedKeys.v21055, maskMove57), (EN.Certificate.SharedKeys.v21081, maskMove33), (EN.Certificate.SharedKeys.v17557, maskMove58), (EN.Certificate.SharedKeys.v17605, maskMove35), (EN.Certificate.SharedKeys.v20519, maskMove59), (EN.Certificate.SharedKeys.v20625, maskMove37), (EN.Certificate.SharedKeys.v20519, maskMove60), (EN.Certificate.SharedKeys.v20625, maskMove39), (EN.Certificate.SharedKeys.v21320, maskMove61), (EN.Certificate.SharedKeys.v21368, maskMove41), (EN.Certificate.SharedKeys.v20519, maskMove62), (EN.Certificate.SharedKeys.v20625, maskMove43), (EN.Certificate.SharedKeys.v21320, maskMove63), (EN.Certificate.SharedKeys.v21368, maskMove45), (EN.Certificate.SharedKeys.v21320, maskMove64), (EN.Certificate.SharedKeys.v21368, maskMove82), (EN.Certificate.SharedKeys.v21492, maskMove65), (EN.Certificate.SharedKeys.v21517, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-274345) 16777216, #[(⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04427, maskMove83), (EN.Certificate.SharedKeys.v17100, maskMove66), (EN.Certificate.SharedKeys.v17225, maskMove20), (EN.Certificate.SharedKeys.v17375, maskMove51), (EN.Certificate.SharedKeys.v17440, maskMove21), (EN.Certificate.SharedKeys.v19246, maskMove67), (EN.Certificate.SharedKeys.v19322, maskMove24), (EN.Certificate.SharedKeys.v19784, maskMove53), (EN.Certificate.SharedKeys.v19877, maskMove25), (EN.Certificate.SharedKeys.v19246, maskMove68), (EN.Certificate.SharedKeys.v19322, maskMove28), (EN.Certificate.SharedKeys.v19784, maskMove55), (EN.Certificate.SharedKeys.v19877, maskMove29), (EN.Certificate.SharedKeys.v20905, maskMove69), (EN.Certificate.SharedKeys.v20925, maskMove32), (EN.Certificate.SharedKeys.v21055, maskMove57), (EN.Certificate.SharedKeys.v21081, maskMove33), (EN.Certificate.SharedKeys.v20251, maskMove70), (EN.Certificate.SharedKeys.v20338, maskMove36), (EN.Certificate.SharedKeys.v20519, maskMove59), (EN.Certificate.SharedKeys.v20625, maskMove37), (EN.Certificate.SharedKeys.v21205, maskMove71), (EN.Certificate.SharedKeys.v21244, maskMove40), (EN.Certificate.SharedKeys.v21320, maskMove61), (EN.Certificate.SharedKeys.v21368, maskMove41), (EN.Certificate.SharedKeys.v21205, maskMove72), (EN.Certificate.SharedKeys.v21244, maskMove44), (EN.Certificate.SharedKeys.v21320, maskMove63), (EN.Certificate.SharedKeys.v21368, maskMove45), (EN.Certificate.SharedKeys.v21430, maskMove73), (EN.Certificate.SharedKeys.v21464, maskMove48), (EN.Certificate.SharedKeys.v21492, maskMove65), (EN.Certificate.SharedKeys.v21517, maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-274345) 16777216, #[(⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def row11 : WeightedRow := ⟨mkRat (-274345) 16777216, #[(⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (422225) 67108864, #[(⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04426, maskMove17), (EN.Certificate.SharedKeys.v17470, maskMove80), (EN.Certificate.SharedKeys.v17502, maskMove34), (EN.Certificate.SharedKeys.v17557, maskMove58), (EN.Certificate.SharedKeys.v17605, maskMove35), (EN.Certificate.SharedKeys.v20251, maskMove70), (EN.Certificate.SharedKeys.v20338, maskMove36), (EN.Certificate.SharedKeys.v20519, maskMove59), (EN.Certificate.SharedKeys.v20625, maskMove37), (EN.Certificate.SharedKeys.v20251, maskMove76), (EN.Certificate.SharedKeys.v20338, maskMove38), (EN.Certificate.SharedKeys.v20519, maskMove60), (EN.Certificate.SharedKeys.v20625, maskMove39), (EN.Certificate.SharedKeys.v21205, maskMove71), (EN.Certificate.SharedKeys.v21244, maskMove40), (EN.Certificate.SharedKeys.v21320, maskMove61), (EN.Certificate.SharedKeys.v21368, maskMove41), (EN.Certificate.SharedKeys.v20251, maskMove79), (EN.Certificate.SharedKeys.v20338, maskMove42), (EN.Certificate.SharedKeys.v20519, maskMove62), (EN.Certificate.SharedKeys.v20625, maskMove43), (EN.Certificate.SharedKeys.v21205, maskMove72), (EN.Certificate.SharedKeys.v21244, maskMove44), (EN.Certificate.SharedKeys.v21320, maskMove63), (EN.Certificate.SharedKeys.v21368, maskMove45), (EN.Certificate.SharedKeys.v21205, maskMove77), (EN.Certificate.SharedKeys.v21244, maskMove81), (EN.Certificate.SharedKeys.v21320, maskMove64), (EN.Certificate.SharedKeys.v21368, maskMove82), (EN.Certificate.SharedKeys.v21430, maskMove73), (EN.Certificate.SharedKeys.v21464, maskMove48), (EN.Certificate.SharedKeys.v21492, maskMove65), (EN.Certificate.SharedKeys.v21517, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1568327) 67108864, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04435, maskMove17), (EN.Certificate.SharedKeys.v16086, maskMove18), (EN.Certificate.SharedKeys.v16127, maskMove19), (EN.Certificate.SharedKeys.v17226, maskMove20), (EN.Certificate.SharedKeys.v17441, maskMove21), (EN.Certificate.SharedKeys.v17227, maskMove22), (EN.Certificate.SharedKeys.v17442, maskMove23), (EN.Certificate.SharedKeys.v19323, maskMove24), (EN.Certificate.SharedKeys.v19879, maskMove25), (EN.Certificate.SharedKeys.v17227, maskMove26), (EN.Certificate.SharedKeys.v17442, maskMove27), (EN.Certificate.SharedKeys.v19323, maskMove28), (EN.Certificate.SharedKeys.v19879, maskMove29), (EN.Certificate.SharedKeys.v19324, maskMove30), (EN.Certificate.SharedKeys.v19880, maskMove31), (EN.Certificate.SharedKeys.v20926, maskMove32), (EN.Certificate.SharedKeys.v21083, maskMove33), (EN.Certificate.SharedKeys.v17505, maskMove34), (EN.Certificate.SharedKeys.v17608, maskMove35), (EN.Certificate.SharedKeys.v20340, maskMove36), (EN.Certificate.SharedKeys.v20628, maskMove37), (EN.Certificate.SharedKeys.v20341, maskMove38), (EN.Certificate.SharedKeys.v20629, maskMove39), (EN.Certificate.SharedKeys.v21246, maskMove40), (EN.Certificate.SharedKeys.v21371, maskMove41), (EN.Certificate.SharedKeys.v20341, maskMove42), (EN.Certificate.SharedKeys.v20629, maskMove43), (EN.Certificate.SharedKeys.v21246, maskMove44), (EN.Certificate.SharedKeys.v21371, maskMove45), (EN.Certificate.SharedKeys.v21247, maskMove81), (EN.Certificate.SharedKeys.v21372, maskMove82), (EN.Certificate.SharedKeys.v21467, maskMove48), (EN.Certificate.SharedKeys.v21519, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (75725) 16777216, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04434, maskMove17), (EN.Certificate.SharedKeys.v16105, maskMove84), (EN.Certificate.SharedKeys.v16127, maskMove19), (EN.Certificate.SharedKeys.v17376, maskMove51), (EN.Certificate.SharedKeys.v17441, maskMove21), (EN.Certificate.SharedKeys.v17378, maskMove52), (EN.Certificate.SharedKeys.v17442, maskMove23), (EN.Certificate.SharedKeys.v19786, maskMove53), (EN.Certificate.SharedKeys.v19879, maskMove25), (EN.Certificate.SharedKeys.v17378, maskMove54), (EN.Certificate.SharedKeys.v17442, maskMove27), (EN.Certificate.SharedKeys.v19786, maskMove55), (EN.Certificate.SharedKeys.v19879, maskMove29), (EN.Certificate.SharedKeys.v19787, maskMove56), (EN.Certificate.SharedKeys.v19880, maskMove31), (EN.Certificate.SharedKeys.v21057, maskMove57), (EN.Certificate.SharedKeys.v21083, maskMove33), (EN.Certificate.SharedKeys.v17560, maskMove58), (EN.Certificate.SharedKeys.v17608, maskMove35), (EN.Certificate.SharedKeys.v20522, maskMove59), (EN.Certificate.SharedKeys.v20628, maskMove37), (EN.Certificate.SharedKeys.v20523, maskMove60), (EN.Certificate.SharedKeys.v20629, maskMove39), (EN.Certificate.SharedKeys.v21323, maskMove61), (EN.Certificate.SharedKeys.v21371, maskMove41), (EN.Certificate.SharedKeys.v20523, maskMove62), (EN.Certificate.SharedKeys.v20629, maskMove43), (EN.Certificate.SharedKeys.v21323, maskMove63), (EN.Certificate.SharedKeys.v21371, maskMove45), (EN.Certificate.SharedKeys.v21324, maskMove64), (EN.Certificate.SharedKeys.v21372, maskMove82), (EN.Certificate.SharedKeys.v21494, maskMove65), (EN.Certificate.SharedKeys.v21519, maskMove49)]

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
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1270973) 33554432, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04433, maskMove17), (EN.Certificate.SharedKeys.v17101, maskMove66), (EN.Certificate.SharedKeys.v17226, maskMove20), (EN.Certificate.SharedKeys.v17376, maskMove51), (EN.Certificate.SharedKeys.v17441, maskMove21), (EN.Certificate.SharedKeys.v19247, maskMove67), (EN.Certificate.SharedKeys.v19323, maskMove24), (EN.Certificate.SharedKeys.v19786, maskMove53), (EN.Certificate.SharedKeys.v19879, maskMove25), (EN.Certificate.SharedKeys.v19247, maskMove68), (EN.Certificate.SharedKeys.v19323, maskMove28), (EN.Certificate.SharedKeys.v19786, maskMove55), (EN.Certificate.SharedKeys.v19879, maskMove29), (EN.Certificate.SharedKeys.v20906, maskMove69), (EN.Certificate.SharedKeys.v20926, maskMove32), (EN.Certificate.SharedKeys.v21057, maskMove57), (EN.Certificate.SharedKeys.v21083, maskMove33), (EN.Certificate.SharedKeys.v20253, maskMove70), (EN.Certificate.SharedKeys.v20340, maskMove36), (EN.Certificate.SharedKeys.v20522, maskMove59), (EN.Certificate.SharedKeys.v20628, maskMove37), (EN.Certificate.SharedKeys.v21207, maskMove71), (EN.Certificate.SharedKeys.v21246, maskMove40), (EN.Certificate.SharedKeys.v21323, maskMove61), (EN.Certificate.SharedKeys.v21371, maskMove41), (EN.Certificate.SharedKeys.v21207, maskMove72), (EN.Certificate.SharedKeys.v21246, maskMove44), (EN.Certificate.SharedKeys.v21323, maskMove63), (EN.Certificate.SharedKeys.v21371, maskMove45), (EN.Certificate.SharedKeys.v21433, maskMove73), (EN.Certificate.SharedKeys.v21467, maskMove48), (EN.Certificate.SharedKeys.v21494, maskMove65), (EN.Certificate.SharedKeys.v21519, maskMove49)]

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

end EN.Certificate.ReplayDegreeRows.Rows03216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 131551
  destination := 2939
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 495
  destination := 255
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2543
  destination := 959
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 2559
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8687
  destination := 959
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 8703
  destination := 1023
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10735
  destination := 2015
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10751
  destination := 2047
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 16895
  destination := 1023
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18927
  destination := 2015
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 18943
  destination := 2047
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25071
  destination := 2015
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27135
  destination := 4095
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2303
  destination := 959
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8447
  destination := 959
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10495
  destination := 2015
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 16639
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 18687
  destination := 2015
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24831
  destination := 2015
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26879
  destination := 4063
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2287
  destination := 955
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10479
  destination := 2013
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18671
  destination := 2013
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 26863
  destination := 4061
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8431
  destination := 955
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-9306135) 67108864, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04432, maskMove0), (EN.Certificate.SharedKeys.v17102, maskMove1), (EN.Certificate.SharedKeys.v17227, maskMove2), (EN.Certificate.SharedKeys.v17378, maskMove3), (EN.Certificate.SharedKeys.v17442, maskMove4), (EN.Certificate.SharedKeys.v19247, maskMove5), (EN.Certificate.SharedKeys.v19323, maskMove6), (EN.Certificate.SharedKeys.v19786, maskMove7), (EN.Certificate.SharedKeys.v19879, maskMove8), (EN.Certificate.SharedKeys.v19248, maskMove9), (EN.Certificate.SharedKeys.v19324, maskMove10), (EN.Certificate.SharedKeys.v19787, maskMove11), (EN.Certificate.SharedKeys.v19880, maskMove12), (EN.Certificate.SharedKeys.v20906, maskMove13), (EN.Certificate.SharedKeys.v20926, maskMove14), (EN.Certificate.SharedKeys.v21057, maskMove15), (EN.Certificate.SharedKeys.v21083, maskMove16), (EN.Certificate.SharedKeys.v20254, maskMove17), (EN.Certificate.SharedKeys.v20341, maskMove18), (EN.Certificate.SharedKeys.v20523, maskMove19), (EN.Certificate.SharedKeys.v20629, maskMove20), (EN.Certificate.SharedKeys.v21207, maskMove21), (EN.Certificate.SharedKeys.v21246, maskMove22), (EN.Certificate.SharedKeys.v21323, maskMove23), (EN.Certificate.SharedKeys.v21371, maskMove24), (EN.Certificate.SharedKeys.v21208, maskMove25), (EN.Certificate.SharedKeys.v21247, maskMove26), (EN.Certificate.SharedKeys.v21324, maskMove27), (EN.Certificate.SharedKeys.v21372, maskMove28), (EN.Certificate.SharedKeys.v21433, maskMove29), (EN.Certificate.SharedKeys.v21467, maskMove30), (EN.Certificate.SharedKeys.v21494, maskMove31), (EN.Certificate.SharedKeys.v21519, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-9306135) 67108864, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-472755) 16777216, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04431, maskMove33), (EN.Certificate.SharedKeys.v17472, maskMove34), (EN.Certificate.SharedKeys.v17505, maskMove35), (EN.Certificate.SharedKeys.v17560, maskMove36), (EN.Certificate.SharedKeys.v17608, maskMove37), (EN.Certificate.SharedKeys.v20253, maskMove38), (EN.Certificate.SharedKeys.v20340, maskMove39), (EN.Certificate.SharedKeys.v20522, maskMove40), (EN.Certificate.SharedKeys.v20628, maskMove41), (EN.Certificate.SharedKeys.v20254, maskMove17), (EN.Certificate.SharedKeys.v20341, maskMove18), (EN.Certificate.SharedKeys.v20523, maskMove19), (EN.Certificate.SharedKeys.v20629, maskMove20), (EN.Certificate.SharedKeys.v21207, maskMove21), (EN.Certificate.SharedKeys.v21246, maskMove22), (EN.Certificate.SharedKeys.v21323, maskMove23), (EN.Certificate.SharedKeys.v21371, maskMove24), (EN.Certificate.SharedKeys.v20254, maskMove42), (EN.Certificate.SharedKeys.v20341, maskMove43), (EN.Certificate.SharedKeys.v20523, maskMove44), (EN.Certificate.SharedKeys.v20629, maskMove45), (EN.Certificate.SharedKeys.v21207, maskMove46), (EN.Certificate.SharedKeys.v21246, maskMove47), (EN.Certificate.SharedKeys.v21323, maskMove48), (EN.Certificate.SharedKeys.v21371, maskMove49), (EN.Certificate.SharedKeys.v21208, maskMove25), (EN.Certificate.SharedKeys.v21247, maskMove26), (EN.Certificate.SharedKeys.v21324, maskMove27), (EN.Certificate.SharedKeys.v21372, maskMove28), (EN.Certificate.SharedKeys.v21433, maskMove29), (EN.Certificate.SharedKeys.v21467, maskMove30), (EN.Certificate.SharedKeys.v21494, maskMove31), (EN.Certificate.SharedKeys.v21519, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-895705) 33554432, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01785, maskMove50), (EN.Certificate.SharedKeys.v04441, maskMove51), (EN.Certificate.SharedKeys.v04477, maskMove52), (EN.Certificate.SharedKeys.v08027, maskMove53), (EN.Certificate.SharedKeys.v08161, maskMove54), (EN.Certificate.SharedKeys.v08047, maskMove55), (EN.Certificate.SharedKeys.v08201, maskMove56), (EN.Certificate.SharedKeys.v11427, maskMove57), (EN.Certificate.SharedKeys.v11685, maskMove58), (EN.Certificate.SharedKeys.v08047, maskMove59), (EN.Certificate.SharedKeys.v08201, maskMove60), (EN.Certificate.SharedKeys.v11427, maskMove61), (EN.Certificate.SharedKeys.v11685, maskMove62), (EN.Certificate.SharedKeys.v11460, maskMove63), (EN.Certificate.SharedKeys.v11736, maskMove64), (EN.Certificate.SharedKeys.v11887, maskMove65), (EN.Certificate.SharedKeys.v11926, maskMove66)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (165623) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01789, maskMove50), (EN.Certificate.SharedKeys.v04398, maskMove33), (EN.Certificate.SharedKeys.v04477, maskMove52), (EN.Certificate.SharedKeys.v07915, maskMove67), (EN.Certificate.SharedKeys.v08161, maskMove54), (EN.Certificate.SharedKeys.v07986, maskMove68), (EN.Certificate.SharedKeys.v08201, maskMove56), (EN.Certificate.SharedKeys.v11345, maskMove69), (EN.Certificate.SharedKeys.v11685, maskMove58), (EN.Certificate.SharedKeys.v07986, maskMove70), (EN.Certificate.SharedKeys.v08201, maskMove60), (EN.Certificate.SharedKeys.v11345, maskMove71), (EN.Certificate.SharedKeys.v11685, maskMove62), (EN.Certificate.SharedKeys.v11399, maskMove72), (EN.Certificate.SharedKeys.v11736, maskMove64), (EN.Certificate.SharedKeys.v11862, maskMove73), (EN.Certificate.SharedKeys.v11926, maskMove66)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-434465) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01784, maskMove50), (EN.Certificate.SharedKeys.v07501, maskMove74), (EN.Certificate.SharedKeys.v07915, maskMove67), (EN.Certificate.SharedKeys.v08027, maskMove53), (EN.Certificate.SharedKeys.v08161, maskMove54), (EN.Certificate.SharedKeys.v11000, maskMove75), (EN.Certificate.SharedKeys.v11345, maskMove69), (EN.Certificate.SharedKeys.v11427, maskMove57), (EN.Certificate.SharedKeys.v11685, maskMove58), (EN.Certificate.SharedKeys.v11000, maskMove76), (EN.Certificate.SharedKeys.v11345, maskMove71), (EN.Certificate.SharedKeys.v11427, maskMove61), (EN.Certificate.SharedKeys.v11685, maskMove62), (EN.Certificate.SharedKeys.v11791, maskMove77), (EN.Certificate.SharedKeys.v11862, maskMove73), (EN.Certificate.SharedKeys.v11887, maskMove65), (EN.Certificate.SharedKeys.v11926, maskMove66)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-40931) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01783, maskMove78), (EN.Certificate.SharedKeys.v07533, maskMove79), (EN.Certificate.SharedKeys.v07986, maskMove68), (EN.Certificate.SharedKeys.v08047, maskMove55), (EN.Certificate.SharedKeys.v08201, maskMove56), (EN.Certificate.SharedKeys.v11000, maskMove75), (EN.Certificate.SharedKeys.v11345, maskMove69), (EN.Certificate.SharedKeys.v11427, maskMove57), (EN.Certificate.SharedKeys.v11685, maskMove58), (EN.Certificate.SharedKeys.v11051, maskMove80), (EN.Certificate.SharedKeys.v11399, maskMove72), (EN.Certificate.SharedKeys.v11460, maskMove63), (EN.Certificate.SharedKeys.v11736, maskMove64), (EN.Certificate.SharedKeys.v11791, maskMove77), (EN.Certificate.SharedKeys.v11862, maskMove73), (EN.Certificate.SharedKeys.v11887, maskMove65), (EN.Certificate.SharedKeys.v11926, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-40931) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1821221) 67108864, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04441, maskMove33), (EN.Certificate.SharedKeys.v16087, maskMove81), (EN.Certificate.SharedKeys.v16128, maskMove82), (EN.Certificate.SharedKeys.v17229, maskMove83), (EN.Certificate.SharedKeys.v17444, maskMove84), (EN.Certificate.SharedKeys.v17232, maskMove2), (EN.Certificate.SharedKeys.v17448, maskMove4), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v19886, maskMove8), (EN.Certificate.SharedKeys.v17232, maskMove85), (EN.Certificate.SharedKeys.v17448, maskMove86), (EN.Certificate.SharedKeys.v19326, maskMove87), (EN.Certificate.SharedKeys.v19886, maskMove88), (EN.Certificate.SharedKeys.v19331, maskMove10), (EN.Certificate.SharedKeys.v19891, maskMove12), (EN.Certificate.SharedKeys.v20927, maskMove14), (EN.Certificate.SharedKeys.v21086, maskMove16), (EN.Certificate.SharedKeys.v17512, maskMove35), (EN.Certificate.SharedKeys.v17619, maskMove37), (EN.Certificate.SharedKeys.v20351, maskMove39), (EN.Certificate.SharedKeys.v20645, maskMove41), (EN.Certificate.SharedKeys.v20355, maskMove18), (EN.Certificate.SharedKeys.v20649, maskMove20), (EN.Certificate.SharedKeys.v21250, maskMove22), (EN.Certificate.SharedKeys.v21378, maskMove24), (EN.Certificate.SharedKeys.v20355, maskMove43), (EN.Certificate.SharedKeys.v20649, maskMove45), (EN.Certificate.SharedKeys.v21250, maskMove47), (EN.Certificate.SharedKeys.v21378, maskMove49), (EN.Certificate.SharedKeys.v21256, maskMove26), (EN.Certificate.SharedKeys.v21384, maskMove28), (EN.Certificate.SharedKeys.v21475, maskMove30), (EN.Certificate.SharedKeys.v21520, maskMove32)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (428191) 67108864, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04440, maskMove33), (EN.Certificate.SharedKeys.v16100, maskMove89), (EN.Certificate.SharedKeys.v16128, maskMove82), (EN.Certificate.SharedKeys.v17380, maskMove90), (EN.Certificate.SharedKeys.v17444, maskMove84), (EN.Certificate.SharedKeys.v17387, maskMove3), (EN.Certificate.SharedKeys.v17448, maskMove4), (EN.Certificate.SharedKeys.v19793, maskMove7), (EN.Certificate.SharedKeys.v19886, maskMove8), (EN.Certificate.SharedKeys.v17387, maskMove91), (EN.Certificate.SharedKeys.v17448, maskMove86), (EN.Certificate.SharedKeys.v19793, maskMove92), (EN.Certificate.SharedKeys.v19886, maskMove88), (EN.Certificate.SharedKeys.v19798, maskMove11), (EN.Certificate.SharedKeys.v19891, maskMove12), (EN.Certificate.SharedKeys.v21062, maskMove15), (EN.Certificate.SharedKeys.v21086, maskMove16), (EN.Certificate.SharedKeys.v17562, maskMove93), (EN.Certificate.SharedKeys.v17619, maskMove37), (EN.Certificate.SharedKeys.v20539, maskMove40), (EN.Certificate.SharedKeys.v20645, maskMove41), (EN.Certificate.SharedKeys.v20543, maskMove19), (EN.Certificate.SharedKeys.v20649, maskMove20), (EN.Certificate.SharedKeys.v21338, maskMove23), (EN.Certificate.SharedKeys.v21378, maskMove24), (EN.Certificate.SharedKeys.v20543, maskMove44), (EN.Certificate.SharedKeys.v20649, maskMove45), (EN.Certificate.SharedKeys.v21338, maskMove48), (EN.Certificate.SharedKeys.v21378, maskMove49), (EN.Certificate.SharedKeys.v21344, maskMove27), (EN.Certificate.SharedKeys.v21384, maskMove28), (EN.Certificate.SharedKeys.v21495, maskMove31), (EN.Certificate.SharedKeys.v21520, maskMove32)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (591859) 67108864, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04439, maskMove33), (EN.Certificate.SharedKeys.v17104, maskMove94), (EN.Certificate.SharedKeys.v17229, maskMove83), (EN.Certificate.SharedKeys.v17380, maskMove90), (EN.Certificate.SharedKeys.v17444, maskMove84), (EN.Certificate.SharedKeys.v19250, maskMove5), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v19793, maskMove7), (EN.Certificate.SharedKeys.v19886, maskMove8), (EN.Certificate.SharedKeys.v19250, maskMove95), (EN.Certificate.SharedKeys.v19326, maskMove87), (EN.Certificate.SharedKeys.v19793, maskMove92), (EN.Certificate.SharedKeys.v19886, maskMove88), (EN.Certificate.SharedKeys.v20908, maskMove13), (EN.Certificate.SharedKeys.v20927, maskMove14), (EN.Certificate.SharedKeys.v21062, maskMove15), (EN.Certificate.SharedKeys.v21086, maskMove16), (EN.Certificate.SharedKeys.v20264, maskMove38), (EN.Certificate.SharedKeys.v20351, maskMove39), (EN.Certificate.SharedKeys.v20539, maskMove40), (EN.Certificate.SharedKeys.v20645, maskMove41), (EN.Certificate.SharedKeys.v21216, maskMove21), (EN.Certificate.SharedKeys.v21250, maskMove22), (EN.Certificate.SharedKeys.v21338, maskMove23), (EN.Certificate.SharedKeys.v21378, maskMove24), (EN.Certificate.SharedKeys.v21216, maskMove46), (EN.Certificate.SharedKeys.v21250, maskMove47), (EN.Certificate.SharedKeys.v21338, maskMove48), (EN.Certificate.SharedKeys.v21378, maskMove49), (EN.Certificate.SharedKeys.v21441, maskMove29), (EN.Certificate.SharedKeys.v21475, maskMove30), (EN.Certificate.SharedKeys.v21495, maskMove31), (EN.Certificate.SharedKeys.v21520, maskMove32)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-100215) 16777216, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04438, maskMove0), (EN.Certificate.SharedKeys.v17107, maskMove1), (EN.Certificate.SharedKeys.v17232, maskMove2), (EN.Certificate.SharedKeys.v17387, maskMove3), (EN.Certificate.SharedKeys.v17448, maskMove4), (EN.Certificate.SharedKeys.v19250, maskMove5), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v19793, maskMove7), (EN.Certificate.SharedKeys.v19886, maskMove8), (EN.Certificate.SharedKeys.v19255, maskMove9), (EN.Certificate.SharedKeys.v19331, maskMove10), (EN.Certificate.SharedKeys.v19798, maskMove11), (EN.Certificate.SharedKeys.v19891, maskMove12), (EN.Certificate.SharedKeys.v20908, maskMove13), (EN.Certificate.SharedKeys.v20927, maskMove14), (EN.Certificate.SharedKeys.v21062, maskMove15), (EN.Certificate.SharedKeys.v21086, maskMove16), (EN.Certificate.SharedKeys.v20268, maskMove17), (EN.Certificate.SharedKeys.v20355, maskMove18), (EN.Certificate.SharedKeys.v20543, maskMove19), (EN.Certificate.SharedKeys.v20649, maskMove20), (EN.Certificate.SharedKeys.v21216, maskMove21), (EN.Certificate.SharedKeys.v21250, maskMove22), (EN.Certificate.SharedKeys.v21338, maskMove23), (EN.Certificate.SharedKeys.v21378, maskMove24), (EN.Certificate.SharedKeys.v21222, maskMove25), (EN.Certificate.SharedKeys.v21256, maskMove26), (EN.Certificate.SharedKeys.v21344, maskMove27), (EN.Certificate.SharedKeys.v21384, maskMove28), (EN.Certificate.SharedKeys.v21441, maskMove29), (EN.Certificate.SharedKeys.v21475, maskMove30), (EN.Certificate.SharedKeys.v21495, maskMove31), (EN.Certificate.SharedKeys.v21520, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-100215) 16777216, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2579) 8388608, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04437, maskMove33), (EN.Certificate.SharedKeys.v17479, maskMove34), (EN.Certificate.SharedKeys.v17512, maskMove35), (EN.Certificate.SharedKeys.v17562, maskMove93), (EN.Certificate.SharedKeys.v17619, maskMove37), (EN.Certificate.SharedKeys.v20264, maskMove38), (EN.Certificate.SharedKeys.v20351, maskMove39), (EN.Certificate.SharedKeys.v20539, maskMove40), (EN.Certificate.SharedKeys.v20645, maskMove41), (EN.Certificate.SharedKeys.v20268, maskMove17), (EN.Certificate.SharedKeys.v20355, maskMove18), (EN.Certificate.SharedKeys.v20543, maskMove19), (EN.Certificate.SharedKeys.v20649, maskMove20), (EN.Certificate.SharedKeys.v21216, maskMove21), (EN.Certificate.SharedKeys.v21250, maskMove22), (EN.Certificate.SharedKeys.v21338, maskMove23), (EN.Certificate.SharedKeys.v21378, maskMove24), (EN.Certificate.SharedKeys.v20268, maskMove42), (EN.Certificate.SharedKeys.v20355, maskMove43), (EN.Certificate.SharedKeys.v20543, maskMove44), (EN.Certificate.SharedKeys.v20649, maskMove45), (EN.Certificate.SharedKeys.v21216, maskMove46), (EN.Certificate.SharedKeys.v21250, maskMove47), (EN.Certificate.SharedKeys.v21338, maskMove48), (EN.Certificate.SharedKeys.v21378, maskMove49), (EN.Certificate.SharedKeys.v21222, maskMove25), (EN.Certificate.SharedKeys.v21256, maskMove26), (EN.Certificate.SharedKeys.v21344, maskMove27), (EN.Certificate.SharedKeys.v21384, maskMove28), (EN.Certificate.SharedKeys.v21441, maskMove29), (EN.Certificate.SharedKeys.v21475, maskMove30), (EN.Certificate.SharedKeys.v21495, maskMove31), (EN.Certificate.SharedKeys.v21520, maskMove32)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-51767) 4194304, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01801, maskMove50), (EN.Certificate.SharedKeys.v04447, maskMove51), (EN.Certificate.SharedKeys.v04482, maskMove52), (EN.Certificate.SharedKeys.v08034, maskMove53), (EN.Certificate.SharedKeys.v08173, maskMove54), (EN.Certificate.SharedKeys.v08034, maskMove55), (EN.Certificate.SharedKeys.v08173, maskMove56), (EN.Certificate.SharedKeys.v11433, maskMove57), (EN.Certificate.SharedKeys.v11691, maskMove58), (EN.Certificate.SharedKeys.v08053, maskMove59), (EN.Certificate.SharedKeys.v08206, maskMove60), (EN.Certificate.SharedKeys.v11440, maskMove61), (EN.Certificate.SharedKeys.v11698, maskMove62), (EN.Certificate.SharedKeys.v11440, maskMove63), (EN.Certificate.SharedKeys.v11698, maskMove64), (EN.Certificate.SharedKeys.v11893, maskMove65), (EN.Certificate.SharedKeys.v11931, maskMove66)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (156691) 33554432, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01805, maskMove50), (EN.Certificate.SharedKeys.v04404, maskMove33), (EN.Certificate.SharedKeys.v04482, maskMove52), (EN.Certificate.SharedKeys.v07928, maskMove67), (EN.Certificate.SharedKeys.v08173, maskMove54), (EN.Certificate.SharedKeys.v07928, maskMove68), (EN.Certificate.SharedKeys.v08173, maskMove56), (EN.Certificate.SharedKeys.v11351, maskMove69), (EN.Certificate.SharedKeys.v11691, maskMove58), (EN.Certificate.SharedKeys.v07992, maskMove70), (EN.Certificate.SharedKeys.v08206, maskMove60), (EN.Certificate.SharedKeys.v11358, maskMove71), (EN.Certificate.SharedKeys.v11698, maskMove62), (EN.Certificate.SharedKeys.v11358, maskMove72), (EN.Certificate.SharedKeys.v11698, maskMove64), (EN.Certificate.SharedKeys.v11867, maskMove73), (EN.Certificate.SharedKeys.v11931, maskMove66)]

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

end EN.Certificate.ReplayDegreeRows.Rows03232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2287
  destination := 955
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2303
  destination := 959
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2543
  destination := 959
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2559
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10479
  destination := 2013
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10495
  destination := 2015
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10735
  destination := 2015
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10751
  destination := 2047
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 18671
  destination := 2013
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 18687
  destination := 2015
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18927
  destination := 2015
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18943
  destination := 2047
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26863
  destination := 4061
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26879
  destination := 4063
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27135
  destination := 4095
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16623
  destination := 955
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 16639
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 16895
  destination := 1023
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24831
  destination := 2015
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25071
  destination := 2015
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 524767
  destination := 2939
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1022
  destination := 1022
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 2046
  destination := 2046
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 17406
  destination := 3966
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18430
  destination := 4094
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 132094
  destination := 3966
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 133118
  destination := 4094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 148478
  destination := 8126
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 149502
  destination := 8190
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 525310
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 526334
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 541694
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 542718
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 656382
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 672766
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 673790
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1049598
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1050622
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1065982
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1067006
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1180670
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1181694
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1197054
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1198078
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1573886
  destination := 8126
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1574910
  destination := 8190
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1590270
  destination := 16318
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1591294
  destination := 16382
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1704958
  destination := 16318
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1721342
  destination := 32701
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1722366
  destination := 32703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 2014
  destination := 1022
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 18398
  destination := 3966
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 133086
  destination := 3966
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 149470
  destination := 8126
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 542686
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 657374
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1050590
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1066974
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1181662
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1198046
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1591262
  destination := 16318
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1705950
  destination := 16318
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 17374
  destination := 3962
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 148446
  destination := 8124
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 541662
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 672734
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1065950
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1197022
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1590238
  destination := 16316
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1721310
  destination := 32700
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 132062
  destination := 3962
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1180638
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (100697) 67108864, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01800, maskMove0), (EN.Certificate.SharedKeys.v07508, maskMove1), (EN.Certificate.SharedKeys.v07928, maskMove2), (EN.Certificate.SharedKeys.v08034, maskMove3), (EN.Certificate.SharedKeys.v08173, maskMove4), (EN.Certificate.SharedKeys.v11006, maskMove5), (EN.Certificate.SharedKeys.v11351, maskMove6), (EN.Certificate.SharedKeys.v11433, maskMove7), (EN.Certificate.SharedKeys.v11691, maskMove8), (EN.Certificate.SharedKeys.v11013, maskMove9), (EN.Certificate.SharedKeys.v11358, maskMove10), (EN.Certificate.SharedKeys.v11440, maskMove11), (EN.Certificate.SharedKeys.v11698, maskMove12), (EN.Certificate.SharedKeys.v11797, maskMove13), (EN.Certificate.SharedKeys.v11867, maskMove14), (EN.Certificate.SharedKeys.v11893, maskMove15), (EN.Certificate.SharedKeys.v11931, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (100697) 67108864, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1638795) 67108864, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01799, maskMove17), (EN.Certificate.SharedKeys.v07539, maskMove18), (EN.Certificate.SharedKeys.v07992, maskMove19), (EN.Certificate.SharedKeys.v08053, maskMove20), (EN.Certificate.SharedKeys.v08206, maskMove21), (EN.Certificate.SharedKeys.v11013, maskMove9), (EN.Certificate.SharedKeys.v11358, maskMove10), (EN.Certificate.SharedKeys.v11440, maskMove11), (EN.Certificate.SharedKeys.v11698, maskMove12), (EN.Certificate.SharedKeys.v11013, maskMove22), (EN.Certificate.SharedKeys.v11358, maskMove23), (EN.Certificate.SharedKeys.v11440, maskMove24), (EN.Certificate.SharedKeys.v11698, maskMove25), (EN.Certificate.SharedKeys.v11797, maskMove13), (EN.Certificate.SharedKeys.v11867, maskMove14), (EN.Certificate.SharedKeys.v11893, maskMove15), (EN.Certificate.SharedKeys.v11931, maskMove16)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-6993) 8388608, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04447, maskMove26), (EN.Certificate.SharedKeys.v16088, maskMove27), (EN.Certificate.SharedKeys.v16129, maskMove28), (EN.Certificate.SharedKeys.v17230, maskMove29), (EN.Certificate.SharedKeys.v17446, maskMove30), (EN.Certificate.SharedKeys.v17230, maskMove31), (EN.Certificate.SharedKeys.v17446, maskMove32), (EN.Certificate.SharedKeys.v19327, maskMove33), (EN.Certificate.SharedKeys.v19887, maskMove34), (EN.Certificate.SharedKeys.v17233, maskMove35), (EN.Certificate.SharedKeys.v17449, maskMove36), (EN.Certificate.SharedKeys.v19328, maskMove37), (EN.Certificate.SharedKeys.v19888, maskMove38), (EN.Certificate.SharedKeys.v19328, maskMove39), (EN.Certificate.SharedKeys.v19888, maskMove40), (EN.Certificate.SharedKeys.v20928, maskMove41), (EN.Certificate.SharedKeys.v21087, maskMove42), (EN.Certificate.SharedKeys.v17513, maskMove43), (EN.Certificate.SharedKeys.v17620, maskMove44), (EN.Certificate.SharedKeys.v20352, maskMove45), (EN.Certificate.SharedKeys.v20646, maskMove46), (EN.Certificate.SharedKeys.v20352, maskMove47), (EN.Certificate.SharedKeys.v20646, maskMove48), (EN.Certificate.SharedKeys.v21251, maskMove49), (EN.Certificate.SharedKeys.v21379, maskMove50), (EN.Certificate.SharedKeys.v20356, maskMove51), (EN.Certificate.SharedKeys.v20650, maskMove52), (EN.Certificate.SharedKeys.v21252, maskMove53), (EN.Certificate.SharedKeys.v21380, maskMove54), (EN.Certificate.SharedKeys.v21252, maskMove55), (EN.Certificate.SharedKeys.v21380, maskMove56), (EN.Certificate.SharedKeys.v21476, maskMove57), (EN.Certificate.SharedKeys.v21521, maskMove58)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-490327) 33554432, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04446, maskMove26), (EN.Certificate.SharedKeys.v16101, maskMove59), (EN.Certificate.SharedKeys.v16129, maskMove28), (EN.Certificate.SharedKeys.v17382, maskMove60), (EN.Certificate.SharedKeys.v17446, maskMove30), (EN.Certificate.SharedKeys.v17382, maskMove61), (EN.Certificate.SharedKeys.v17446, maskMove32), (EN.Certificate.SharedKeys.v19794, maskMove62), (EN.Certificate.SharedKeys.v19887, maskMove34), (EN.Certificate.SharedKeys.v17388, maskMove63), (EN.Certificate.SharedKeys.v17449, maskMove36), (EN.Certificate.SharedKeys.v19795, maskMove64), (EN.Certificate.SharedKeys.v19888, maskMove38), (EN.Certificate.SharedKeys.v19795, maskMove65), (EN.Certificate.SharedKeys.v19888, maskMove40), (EN.Certificate.SharedKeys.v21063, maskMove66), (EN.Certificate.SharedKeys.v21087, maskMove42), (EN.Certificate.SharedKeys.v17563, maskMove67), (EN.Certificate.SharedKeys.v17620, maskMove44), (EN.Certificate.SharedKeys.v20540, maskMove68), (EN.Certificate.SharedKeys.v20646, maskMove46), (EN.Certificate.SharedKeys.v20540, maskMove69), (EN.Certificate.SharedKeys.v20646, maskMove48), (EN.Certificate.SharedKeys.v21339, maskMove70), (EN.Certificate.SharedKeys.v21379, maskMove50), (EN.Certificate.SharedKeys.v20544, maskMove71), (EN.Certificate.SharedKeys.v20650, maskMove52), (EN.Certificate.SharedKeys.v21340, maskMove72), (EN.Certificate.SharedKeys.v21380, maskMove54), (EN.Certificate.SharedKeys.v21340, maskMove73), (EN.Certificate.SharedKeys.v21380, maskMove56), (EN.Certificate.SharedKeys.v21496, maskMove74), (EN.Certificate.SharedKeys.v21521, maskMove58)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-125001) 67108864, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04445, maskMove75), (EN.Certificate.SharedKeys.v17105, maskMove76), (EN.Certificate.SharedKeys.v17230, maskMove29), (EN.Certificate.SharedKeys.v17382, maskMove60), (EN.Certificate.SharedKeys.v17446, maskMove30), (EN.Certificate.SharedKeys.v19251, maskMove77), (EN.Certificate.SharedKeys.v19327, maskMove33), (EN.Certificate.SharedKeys.v19794, maskMove62), (EN.Certificate.SharedKeys.v19887, maskMove34), (EN.Certificate.SharedKeys.v19252, maskMove78), (EN.Certificate.SharedKeys.v19328, maskMove37), (EN.Certificate.SharedKeys.v19795, maskMove64), (EN.Certificate.SharedKeys.v19888, maskMove38), (EN.Certificate.SharedKeys.v20909, maskMove79), (EN.Certificate.SharedKeys.v20928, maskMove41), (EN.Certificate.SharedKeys.v21063, maskMove66), (EN.Certificate.SharedKeys.v21087, maskMove42), (EN.Certificate.SharedKeys.v20265, maskMove80), (EN.Certificate.SharedKeys.v20352, maskMove45), (EN.Certificate.SharedKeys.v20540, maskMove68), (EN.Certificate.SharedKeys.v20646, maskMove46), (EN.Certificate.SharedKeys.v21217, maskMove81), (EN.Certificate.SharedKeys.v21251, maskMove49), (EN.Certificate.SharedKeys.v21339, maskMove70), (EN.Certificate.SharedKeys.v21379, maskMove50), (EN.Certificate.SharedKeys.v21218, maskMove82), (EN.Certificate.SharedKeys.v21252, maskMove53), (EN.Certificate.SharedKeys.v21340, maskMove72), (EN.Certificate.SharedKeys.v21380, maskMove54), (EN.Certificate.SharedKeys.v21442, maskMove83), (EN.Certificate.SharedKeys.v21476, maskMove57), (EN.Certificate.SharedKeys.v21496, maskMove74), (EN.Certificate.SharedKeys.v21521, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-125001) 67108864, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-296197) 16777216, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04444, maskMove26), (EN.Certificate.SharedKeys.v17108, maskMove84), (EN.Certificate.SharedKeys.v17233, maskMove35), (EN.Certificate.SharedKeys.v17388, maskMove63), (EN.Certificate.SharedKeys.v17449, maskMove36), (EN.Certificate.SharedKeys.v19252, maskMove78), (EN.Certificate.SharedKeys.v19328, maskMove37), (EN.Certificate.SharedKeys.v19795, maskMove64), (EN.Certificate.SharedKeys.v19888, maskMove38), (EN.Certificate.SharedKeys.v19252, maskMove85), (EN.Certificate.SharedKeys.v19328, maskMove39), (EN.Certificate.SharedKeys.v19795, maskMove65), (EN.Certificate.SharedKeys.v19888, maskMove40), (EN.Certificate.SharedKeys.v20909, maskMove79), (EN.Certificate.SharedKeys.v20928, maskMove41), (EN.Certificate.SharedKeys.v21063, maskMove66), (EN.Certificate.SharedKeys.v21087, maskMove42), (EN.Certificate.SharedKeys.v20269, maskMove86), (EN.Certificate.SharedKeys.v20356, maskMove51), (EN.Certificate.SharedKeys.v20544, maskMove71), (EN.Certificate.SharedKeys.v20650, maskMove52), (EN.Certificate.SharedKeys.v21218, maskMove82), (EN.Certificate.SharedKeys.v21252, maskMove53), (EN.Certificate.SharedKeys.v21340, maskMove72), (EN.Certificate.SharedKeys.v21380, maskMove54), (EN.Certificate.SharedKeys.v21218, maskMove87), (EN.Certificate.SharedKeys.v21252, maskMove55), (EN.Certificate.SharedKeys.v21340, maskMove73), (EN.Certificate.SharedKeys.v21380, maskMove56), (EN.Certificate.SharedKeys.v21442, maskMove83), (EN.Certificate.SharedKeys.v21476, maskMove57), (EN.Certificate.SharedKeys.v21496, maskMove74), (EN.Certificate.SharedKeys.v21521, maskMove58)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-444121) 67108864, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04443, maskMove26), (EN.Certificate.SharedKeys.v17480, maskMove88), (EN.Certificate.SharedKeys.v17513, maskMove43), (EN.Certificate.SharedKeys.v17563, maskMove67), (EN.Certificate.SharedKeys.v17620, maskMove44), (EN.Certificate.SharedKeys.v20265, maskMove80), (EN.Certificate.SharedKeys.v20352, maskMove45), (EN.Certificate.SharedKeys.v20540, maskMove68), (EN.Certificate.SharedKeys.v20646, maskMove46), (EN.Certificate.SharedKeys.v20265, maskMove89), (EN.Certificate.SharedKeys.v20352, maskMove47), (EN.Certificate.SharedKeys.v20540, maskMove69), (EN.Certificate.SharedKeys.v20646, maskMove48), (EN.Certificate.SharedKeys.v21217, maskMove81), (EN.Certificate.SharedKeys.v21251, maskMove49), (EN.Certificate.SharedKeys.v21339, maskMove70), (EN.Certificate.SharedKeys.v21379, maskMove50), (EN.Certificate.SharedKeys.v20269, maskMove86), (EN.Certificate.SharedKeys.v20356, maskMove51), (EN.Certificate.SharedKeys.v20544, maskMove71), (EN.Certificate.SharedKeys.v20650, maskMove52), (EN.Certificate.SharedKeys.v21218, maskMove82), (EN.Certificate.SharedKeys.v21252, maskMove53), (EN.Certificate.SharedKeys.v21340, maskMove72), (EN.Certificate.SharedKeys.v21380, maskMove54), (EN.Certificate.SharedKeys.v21218, maskMove87), (EN.Certificate.SharedKeys.v21252, maskMove55), (EN.Certificate.SharedKeys.v21340, maskMove73), (EN.Certificate.SharedKeys.v21380, maskMove56), (EN.Certificate.SharedKeys.v21442, maskMove83), (EN.Certificate.SharedKeys.v21476, maskMove57), (EN.Certificate.SharedKeys.v21496, maskMove74), (EN.Certificate.SharedKeys.v21521, maskMove58)]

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
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1937888450701730636500308849283809137) 48576533260022579878717058408018608128, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04452, maskMove90), (EN.Certificate.SharedKeys.v16108, maskMove91), (EN.Certificate.SharedKeys.v16130, maskMove92), (EN.Certificate.SharedKeys.v17568, maskMove93), (EN.Certificate.SharedKeys.v17623, maskMove94), (EN.Certificate.SharedKeys.v17579, maskMove95), (EN.Certificate.SharedKeys.v17630, maskMove96), (EN.Certificate.SharedKeys.v20696, maskMove97), (EN.Certificate.SharedKeys.v20764, maskMove98), (EN.Certificate.SharedKeys.v17579, maskMove99), (EN.Certificate.SharedKeys.v17630, maskMove100), (EN.Certificate.SharedKeys.v20696, maskMove101), (EN.Certificate.SharedKeys.v20764, maskMove102), (EN.Certificate.SharedKeys.v20704, maskMove103), (EN.Certificate.SharedKeys.v20772, maskMove104), (EN.Certificate.SharedKeys.v21422, maskMove105), (EN.Certificate.SharedKeys.v21484, maskMove106), (EN.Certificate.SharedKeys.v17579, maskMove107), (EN.Certificate.SharedKeys.v17630, maskMove108), (EN.Certificate.SharedKeys.v20696, maskMove109), (EN.Certificate.SharedKeys.v20764, maskMove110), (EN.Certificate.SharedKeys.v20704, maskMove111), (EN.Certificate.SharedKeys.v20772, maskMove112), (EN.Certificate.SharedKeys.v21422, maskMove113), (EN.Certificate.SharedKeys.v21484, maskMove114), (EN.Certificate.SharedKeys.v20704, maskMove115), (EN.Certificate.SharedKeys.v20772, maskMove116), (EN.Certificate.SharedKeys.v21422, maskMove117), (EN.Certificate.SharedKeys.v21484, maskMove118), (EN.Certificate.SharedKeys.v21430, maskMove119), (EN.Certificate.SharedKeys.v21492, maskMove120), (EN.Certificate.SharedKeys.v21529, maskMove121), (EN.Certificate.SharedKeys.v21546, maskMove122)]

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
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-885202470583818612600513630049) 20282409603651670423947251286016, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04451, maskMove90), (EN.Certificate.SharedKeys.v16115, maskMove123), (EN.Certificate.SharedKeys.v16130, maskMove92), (EN.Certificate.SharedKeys.v17585, maskMove124), (EN.Certificate.SharedKeys.v17623, maskMove94), (EN.Certificate.SharedKeys.v17588, maskMove125), (EN.Certificate.SharedKeys.v17630, maskMove96), (EN.Certificate.SharedKeys.v20710, maskMove126), (EN.Certificate.SharedKeys.v20764, maskMove98), (EN.Certificate.SharedKeys.v17588, maskMove127), (EN.Certificate.SharedKeys.v17630, maskMove100), (EN.Certificate.SharedKeys.v20710, maskMove128), (EN.Certificate.SharedKeys.v20764, maskMove102), (EN.Certificate.SharedKeys.v20715, maskMove129), (EN.Certificate.SharedKeys.v20772, maskMove104), (EN.Certificate.SharedKeys.v21434, maskMove130), (EN.Certificate.SharedKeys.v21484, maskMove106), (EN.Certificate.SharedKeys.v17588, maskMove131), (EN.Certificate.SharedKeys.v17630, maskMove108), (EN.Certificate.SharedKeys.v20710, maskMove132), (EN.Certificate.SharedKeys.v20764, maskMove110), (EN.Certificate.SharedKeys.v20715, maskMove133), (EN.Certificate.SharedKeys.v20772, maskMove112), (EN.Certificate.SharedKeys.v21434, maskMove134), (EN.Certificate.SharedKeys.v21484, maskMove114), (EN.Certificate.SharedKeys.v20715, maskMove135), (EN.Certificate.SharedKeys.v20772, maskMove116), (EN.Certificate.SharedKeys.v21434, maskMove136), (EN.Certificate.SharedKeys.v21484, maskMove118), (EN.Certificate.SharedKeys.v21439, maskMove137), (EN.Certificate.SharedKeys.v21492, maskMove120), (EN.Certificate.SharedKeys.v21535, maskMove138), (EN.Certificate.SharedKeys.v21546, maskMove122)]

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
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3153086512936056933557846488187548145) 48576533260022579878717058408018608128, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04450, maskMove90), (EN.Certificate.SharedKeys.v17516, maskMove139), (EN.Certificate.SharedKeys.v17568, maskMove93), (EN.Certificate.SharedKeys.v17585, maskMove124), (EN.Certificate.SharedKeys.v17623, maskMove94), (EN.Certificate.SharedKeys.v20656, maskMove140), (EN.Certificate.SharedKeys.v20696, maskMove97), (EN.Certificate.SharedKeys.v20710, maskMove126), (EN.Certificate.SharedKeys.v20764, maskMove98), (EN.Certificate.SharedKeys.v20656, maskMove141), (EN.Certificate.SharedKeys.v20696, maskMove101), (EN.Certificate.SharedKeys.v20710, maskMove128), (EN.Certificate.SharedKeys.v20764, maskMove102), (EN.Certificate.SharedKeys.v21386, maskMove142), (EN.Certificate.SharedKeys.v21422, maskMove105), (EN.Certificate.SharedKeys.v21434, maskMove130), (EN.Certificate.SharedKeys.v21484, maskMove106), (EN.Certificate.SharedKeys.v20656, maskMove143), (EN.Certificate.SharedKeys.v20696, maskMove109), (EN.Certificate.SharedKeys.v20710, maskMove132), (EN.Certificate.SharedKeys.v20764, maskMove110), (EN.Certificate.SharedKeys.v21386, maskMove144), (EN.Certificate.SharedKeys.v21422, maskMove113), (EN.Certificate.SharedKeys.v21434, maskMove134), (EN.Certificate.SharedKeys.v21484, maskMove114), (EN.Certificate.SharedKeys.v21386, maskMove145), (EN.Certificate.SharedKeys.v21422, maskMove117), (EN.Certificate.SharedKeys.v21434, maskMove136), (EN.Certificate.SharedKeys.v21484, maskMove118), (EN.Certificate.SharedKeys.v21522, maskMove146), (EN.Certificate.SharedKeys.v21529, maskMove121), (EN.Certificate.SharedKeys.v21535, maskMove138), (EN.Certificate.SharedKeys.v21546, maskMove122)]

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
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1327898993087417453650900966741822379) 48576533260022579878717058408018608128, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04449, maskMove147), (EN.Certificate.SharedKeys.v17521, maskMove148), (EN.Certificate.SharedKeys.v17579, maskMove95), (EN.Certificate.SharedKeys.v17588, maskMove125), (EN.Certificate.SharedKeys.v17630, maskMove96), (EN.Certificate.SharedKeys.v20656, maskMove140), (EN.Certificate.SharedKeys.v20696, maskMove97), (EN.Certificate.SharedKeys.v20710, maskMove126), (EN.Certificate.SharedKeys.v20764, maskMove98), (EN.Certificate.SharedKeys.v20664, maskMove149), (EN.Certificate.SharedKeys.v20704, maskMove103), (EN.Certificate.SharedKeys.v20715, maskMove129), (EN.Certificate.SharedKeys.v20772, maskMove104), (EN.Certificate.SharedKeys.v21386, maskMove142), (EN.Certificate.SharedKeys.v21422, maskMove105), (EN.Certificate.SharedKeys.v21434, maskMove130), (EN.Certificate.SharedKeys.v21484, maskMove106), (EN.Certificate.SharedKeys.v20664, maskMove150), (EN.Certificate.SharedKeys.v20704, maskMove111), (EN.Certificate.SharedKeys.v20715, maskMove133), (EN.Certificate.SharedKeys.v20772, maskMove112), (EN.Certificate.SharedKeys.v21386, maskMove144), (EN.Certificate.SharedKeys.v21422, maskMove113), (EN.Certificate.SharedKeys.v21434, maskMove134), (EN.Certificate.SharedKeys.v21484, maskMove114), (EN.Certificate.SharedKeys.v21394, maskMove151), (EN.Certificate.SharedKeys.v21430, maskMove119), (EN.Certificate.SharedKeys.v21439, maskMove137), (EN.Certificate.SharedKeys.v21492, maskMove120), (EN.Certificate.SharedKeys.v21522, maskMove146), (EN.Certificate.SharedKeys.v21529, maskMove121), (EN.Certificate.SharedKeys.v21535, maskMove138), (EN.Certificate.SharedKeys.v21546, maskMove122)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-917251) 33554432, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-917251) 33554432, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (226773794467482527718331751656669849) 13856374333745918986868891555570122752, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04457, maskMove90), (EN.Certificate.SharedKeys.v16109, maskMove91), (EN.Certificate.SharedKeys.v16131, maskMove92), (EN.Certificate.SharedKeys.v17570, maskMove93), (EN.Certificate.SharedKeys.v17625, maskMove94), (EN.Certificate.SharedKeys.v17570, maskMove95), (EN.Certificate.SharedKeys.v17625, maskMove96), (EN.Certificate.SharedKeys.v20697, maskMove97), (EN.Certificate.SharedKeys.v20765, maskMove98), (EN.Certificate.SharedKeys.v17580, maskMove99), (EN.Certificate.SharedKeys.v17631, maskMove100), (EN.Certificate.SharedKeys.v20698, maskMove101), (EN.Certificate.SharedKeys.v20766, maskMove102), (EN.Certificate.SharedKeys.v20698, maskMove103), (EN.Certificate.SharedKeys.v20766, maskMove104), (EN.Certificate.SharedKeys.v21423, maskMove105), (EN.Certificate.SharedKeys.v21485, maskMove106), (EN.Certificate.SharedKeys.v17580, maskMove107), (EN.Certificate.SharedKeys.v17631, maskMove108), (EN.Certificate.SharedKeys.v20698, maskMove109), (EN.Certificate.SharedKeys.v20766, maskMove110), (EN.Certificate.SharedKeys.v20698, maskMove111), (EN.Certificate.SharedKeys.v20766, maskMove112), (EN.Certificate.SharedKeys.v21423, maskMove113), (EN.Certificate.SharedKeys.v21485, maskMove114), (EN.Certificate.SharedKeys.v20705, maskMove115), (EN.Certificate.SharedKeys.v20773, maskMove116), (EN.Certificate.SharedKeys.v21424, maskMove117), (EN.Certificate.SharedKeys.v21486, maskMove118), (EN.Certificate.SharedKeys.v21424, maskMove119), (EN.Certificate.SharedKeys.v21486, maskMove120), (EN.Certificate.SharedKeys.v21530, maskMove121), (EN.Certificate.SharedKeys.v21547, maskMove122)]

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

end EN.Certificate.ReplayDegreeRows.Rows03248
end
