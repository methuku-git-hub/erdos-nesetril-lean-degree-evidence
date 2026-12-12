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

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 131551
  destination := 2939
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 495
  destination := 255
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2543
  destination := 959
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 2559
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8687
  destination := 959
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 4
  source := 8703
  destination := 1023
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10735
  destination := 2015
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10751
  destination := 2047
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 16895
  destination := 1023
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18927
  destination := 2015
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 18943
  destination := 2047
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25071
  destination := 2015
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27135
  destination := 4095
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2303
  destination := 959
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8447
  destination := 959
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10495
  destination := 2015
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 16639
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 18687
  destination := 2015
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24831
  destination := 2015
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26879
  destination := 4063
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2287
  destination := 955
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10479
  destination := 2013
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18671
  destination := 2013
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 26863
  destination := 4061
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8431
  destination := 955
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, ⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, ⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, ⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys127.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys255.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys511.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys955.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (511 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (1007 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (1007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (1023 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (1023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (2939 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (2939 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (2943 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (3067 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (3067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (3071 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (3071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (3899 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (3899 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 3903, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (3903 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (3903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 3965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (3965 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (3965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (3967 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (3967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7101 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7103 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7871 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (15295 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (15295 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (15807 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (15807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (15869 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (15869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (15871 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (15871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[8]? = some ⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[9]? = some ⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 3903, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 3903, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 3965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-9306135) 67108864, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove0), (target56, maskMove1), (target59, maskMove2), (target62, maskMove3), (target65, maskMove4), (target76, maskMove5), (target80, maskMove6), (target84, maskMove7), (target88, maskMove8), (target77, maskMove9), (target81, maskMove10), (target85, maskMove11), (target89, maskMove12), (target108, maskMove13), (target110, maskMove14), (target112, maskMove15), (target114, maskMove16), (target93, maskMove17), (target97, maskMove18), (target101, maskMove19), (target105, maskMove20), (target116, maskMove21), (target120, maskMove22), (target124, maskMove23), (target128, maskMove24), (target117, maskMove25), (target121, maskMove26), (target125, maskMove27), (target129, maskMove28), (target132, maskMove29), (target134, maskMove30), (target136, maskMove31), (target138, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-9306135) 67108864, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-472755) 16777216, #[(⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove33), (target68, maskMove34), (target70, maskMove35), (target72, maskMove36), (target74, maskMove37), (target92, maskMove38), (target96, maskMove39), (target100, maskMove40), (target104, maskMove41), (target93, maskMove17), (target97, maskMove18), (target101, maskMove19), (target105, maskMove20), (target116, maskMove21), (target120, maskMove22), (target124, maskMove23), (target128, maskMove24), (target93, maskMove42), (target97, maskMove43), (target101, maskMove44), (target105, maskMove45), (target116, maskMove46), (target120, maskMove47), (target124, maskMove48), (target128, maskMove49), (target117, maskMove25), (target121, maskMove26), (target125, maskMove27), (target129, maskMove28), (target132, maskMove29), (target134, maskMove30), (target136, maskMove31), (target138, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-895705) 33554432, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove50), (target14, maskMove51), (target16, maskMove52), (target24, maskMove53), (target28, maskMove54), (target26, maskMove55), (target30, maskMove56), (target38, maskMove57), (target42, maskMove58), (target26, maskMove59), (target30, maskMove60), (target38, maskMove61), (target42, maskMove62), (target41, maskMove63), (target45, maskMove64), (target49, maskMove65), (target51, maskMove66)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (165623) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove50), (target6, maskMove33), (target16, maskMove52), (target20, maskMove67), (target28, maskMove54), (target22, maskMove68), (target30, maskMove56), (target34, maskMove69), (target42, maskMove58), (target22, maskMove70), (target30, maskMove60), (target34, maskMove71), (target42, maskMove62), (target37, maskMove72), (target45, maskMove64), (target47, maskMove73), (target51, maskMove66)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-434465) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove50), (target18, maskMove74), (target20, maskMove67), (target24, maskMove53), (target28, maskMove54), (target32, maskMove75), (target34, maskMove69), (target38, maskMove57), (target42, maskMove58), (target32, maskMove76), (target34, maskMove71), (target38, maskMove61), (target42, maskMove62), (target46, maskMove77), (target47, maskMove73), (target49, maskMove65), (target51, maskMove66)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-40931) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove78), (target19, maskMove79), (target22, maskMove68), (target26, maskMove55), (target30, maskMove56), (target32, maskMove75), (target34, maskMove69), (target38, maskMove57), (target42, maskMove58), (target33, maskMove80), (target37, maskMove72), (target41, maskMove63), (target45, maskMove64), (target46, maskMove77), (target47, maskMove73), (target49, maskMove65), (target51, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-40931) 67108864, #[(⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1821221) 67108864, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove33), (target53, maskMove81), (target55, maskMove82), (target60, maskMove83), (target66, maskMove84), (target61, maskMove2), (target67, maskMove4), (target82, maskMove6), (target90, maskMove8), (target61, maskMove85), (target67, maskMove86), (target82, maskMove87), (target90, maskMove88), (target83, maskMove10), (target91, maskMove12), (target111, maskMove14), (target115, maskMove16), (target71, maskMove35), (target75, maskMove37), (target98, maskMove39), (target106, maskMove41), (target99, maskMove18), (target107, maskMove20), (target122, maskMove22), (target130, maskMove24), (target99, maskMove43), (target107, maskMove45), (target122, maskMove47), (target130, maskMove49), (target123, maskMove26), (target131, maskMove28), (target135, maskMove30), (target139, maskMove32)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (428191) 67108864, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove33), (target54, maskMove89), (target55, maskMove82), (target63, maskMove90), (target66, maskMove84), (target64, maskMove3), (target67, maskMove4), (target86, maskMove7), (target90, maskMove8), (target64, maskMove91), (target67, maskMove86), (target86, maskMove92), (target90, maskMove88), (target87, maskMove11), (target91, maskMove12), (target113, maskMove15), (target115, maskMove16), (target73, maskMove93), (target75, maskMove37), (target102, maskMove40), (target106, maskMove41), (target103, maskMove19), (target107, maskMove20), (target126, maskMove23), (target130, maskMove24), (target103, maskMove44), (target107, maskMove45), (target126, maskMove48), (target130, maskMove49), (target127, maskMove27), (target131, maskMove28), (target137, maskMove31), (target139, maskMove32)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (591859) 67108864, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove33), (target57, maskMove94), (target60, maskMove83), (target63, maskMove90), (target66, maskMove84), (target78, maskMove5), (target82, maskMove6), (target86, maskMove7), (target90, maskMove8), (target78, maskMove95), (target82, maskMove87), (target86, maskMove92), (target90, maskMove88), (target109, maskMove13), (target111, maskMove14), (target113, maskMove15), (target115, maskMove16), (target94, maskMove38), (target98, maskMove39), (target102, maskMove40), (target106, maskMove41), (target118, maskMove21), (target122, maskMove22), (target126, maskMove23), (target130, maskMove24), (target118, maskMove46), (target122, maskMove47), (target126, maskMove48), (target130, maskMove49), (target133, maskMove29), (target135, maskMove30), (target137, maskMove31), (target139, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-100215) 16777216, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove0), (target58, maskMove1), (target61, maskMove2), (target64, maskMove3), (target67, maskMove4), (target78, maskMove5), (target82, maskMove6), (target86, maskMove7), (target90, maskMove8), (target79, maskMove9), (target83, maskMove10), (target87, maskMove11), (target91, maskMove12), (target109, maskMove13), (target111, maskMove14), (target113, maskMove15), (target115, maskMove16), (target95, maskMove17), (target99, maskMove18), (target103, maskMove19), (target107, maskMove20), (target118, maskMove21), (target122, maskMove22), (target126, maskMove23), (target130, maskMove24), (target119, maskMove25), (target123, maskMove26), (target127, maskMove27), (target131, maskMove28), (target133, maskMove29), (target135, maskMove30), (target137, maskMove31), (target139, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-100215) 16777216, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2579) 8388608, #[(⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove33), (target69, maskMove34), (target71, maskMove35), (target73, maskMove93), (target75, maskMove37), (target94, maskMove38), (target98, maskMove39), (target102, maskMove40), (target106, maskMove41), (target95, maskMove17), (target99, maskMove18), (target103, maskMove19), (target107, maskMove20), (target118, maskMove21), (target122, maskMove22), (target126, maskMove23), (target130, maskMove24), (target95, maskMove42), (target99, maskMove43), (target103, maskMove44), (target107, maskMove45), (target118, maskMove46), (target122, maskMove47), (target126, maskMove48), (target130, maskMove49), (target119, maskMove25), (target123, maskMove26), (target127, maskMove27), (target131, maskMove28), (target133, maskMove29), (target135, maskMove30), (target137, maskMove31), (target139, maskMove32)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-51767) 4194304, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove50), (target15, maskMove51), (target17, maskMove52), (target25, maskMove53), (target29, maskMove54), (target25, maskMove55), (target29, maskMove56), (target39, maskMove57), (target43, maskMove58), (target27, maskMove59), (target31, maskMove60), (target40, maskMove61), (target44, maskMove62), (target40, maskMove63), (target44, maskMove64), (target50, maskMove65), (target52, maskMove66)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (156691) 33554432, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove50), (target7, maskMove33), (target17, maskMove52), (target21, maskMove67), (target29, maskMove54), (target21, maskMove68), (target29, maskMove56), (target35, maskMove69), (target43, maskMove58), (target23, maskMove70), (target31, maskMove60), (target36, maskMove71), (target44, maskMove62), (target36, maskMove72), (target44, maskMove64), (target48, maskMove73), (target52, maskMove66)]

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

end EN.Certificate.ReplayDegreeRows.Rows03232
