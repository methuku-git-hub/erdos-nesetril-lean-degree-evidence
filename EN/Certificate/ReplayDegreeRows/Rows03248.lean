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

namespace EN.Certificate.ReplayDegreeRows.Rows03248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2287
  destination := 955
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2303
  destination := 959
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2543
  destination := 959
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2559
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10479
  destination := 2013
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10495
  destination := 2015
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10735
  destination := 2015
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10751
  destination := 2047
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 18671
  destination := 2013
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 18687
  destination := 2015
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18927
  destination := 2015
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18943
  destination := 2047
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26863
  destination := 4061
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26879
  destination := 4063
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27119
  destination := 4063
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27135
  destination := 4095
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16623
  destination := 955
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 4
  source := 16639
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 4
  source := 16879
  destination := 959
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 4
  source := 16895
  destination := 1023
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24815
  destination := 2013
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24831
  destination := 2015
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25071
  destination := 2015
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25087
  destination := 2047
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 524767
  destination := 2939
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1022
  destination := 1022
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 2046
  destination := 2046
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 17406
  destination := 3966
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18430
  destination := 4094
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 132094
  destination := 3966
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 5
  source := 133118
  destination := 4094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 5
  source := 148478
  destination := 8126
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 5
  source := 149502
  destination := 8190
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 5
  source := 525310
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 5
  source := 526334
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove101 : CheckedMaskMove where
  level := 5
  source := 541694
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove102 : CheckedMaskMove where
  level := 5
  source := 542718
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove103 : CheckedMaskMove where
  level := 5
  source := 656382
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove104 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove105 : CheckedMaskMove where
  level := 5
  source := 672766
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove106 : CheckedMaskMove where
  level := 5
  source := 673790
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1049598
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1050622
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1065982
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1067006
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1180670
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1181694
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1197054
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1198078
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1573886
  destination := 8126
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1574910
  destination := 8190
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1590270
  destination := 16318
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1591294
  destination := 16382
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1704958
  destination := 16318
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1721342
  destination := 32701
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1722366
  destination := 32703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove123 : CheckedMaskMove where
  level := 5
  source := 2014
  destination := 1022
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove124 : CheckedMaskMove where
  level := 5
  source := 18398
  destination := 3966
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove125 : CheckedMaskMove where
  level := 5
  source := 133086
  destination := 3966
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove126 : CheckedMaskMove where
  level := 5
  source := 149470
  destination := 8126
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove127 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove128 : CheckedMaskMove where
  level := 5
  source := 542686
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove129 : CheckedMaskMove where
  level := 5
  source := 657374
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove130 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1050590
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1066974
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1181662
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1198046
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1591262
  destination := 16318
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1705950
  destination := 16318
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove139 : CheckedMaskMove where
  level := 5
  source := 17374
  destination := 3962
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove140 : CheckedMaskMove where
  level := 5
  source := 148446
  destination := 8124
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove141 : CheckedMaskMove where
  level := 5
  source := 541662
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove142 : CheckedMaskMove where
  level := 5
  source := 672734
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1065950
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1197022
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1590238
  destination := 16316
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1721310
  destination := 32700
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove147 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove148 : CheckedMaskMove where
  level := 5
  source := 132062
  destination := 3962
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove149 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1180638
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨5, 127, 1, 2, #[0, 1, 0, 0, 1]⟩, ⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys127.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 255, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys255.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys510.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys955.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (511 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (1007 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (1007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (1022 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (1022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (1023 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (1023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (2046 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (2046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (2939 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (2939 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (2943 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (3067 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (3067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (3071 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (3071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (3899 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (3899 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (3903 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (3903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (3965 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (3965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (3967 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (3967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (4094 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (4094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7101 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (7103 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (7871 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (7871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (8190 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (8190 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (15295 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (15295 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (15807 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (15807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (15869 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (15869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (15871 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (15871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (32700 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (32700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (32701 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (32701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (32703 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (32703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[0, 1, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨5, 127, 1, 2, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 255, 5, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨6, 955, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[6]? = some ⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[4]? = some ⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[5]? = some ⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[6]? = some ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[4]? = some ⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (100697) 67108864, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target12, maskMove1), (target14, maskMove2), (target16, maskMove3), (target18, maskMove4), (target20, maskMove5), (target22, maskMove6), (target24, maskMove7), (target26, maskMove8), (target21, maskMove9), (target23, maskMove10), (target25, maskMove11), (target27, maskMove12), (target28, maskMove13), (target29, maskMove14), (target30, maskMove15), (target31, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (100697) 67108864, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1638795) 67108864, #[(⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove17), (target13, maskMove18), (target15, maskMove19), (target17, maskMove20), (target19, maskMove21), (target21, maskMove9), (target23, maskMove10), (target25, maskMove11), (target27, maskMove12), (target21, maskMove22), (target23, maskMove23), (target25, maskMove24), (target27, maskMove25), (target28, maskMove13), (target29, maskMove14), (target30, maskMove15), (target31, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-6993) 8388608, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove26), (target32, maskMove27), (target37, maskMove28), (target42, maskMove29), (target46, maskMove30), (target42, maskMove31), (target46, maskMove32), (target66, maskMove33), (target70, maskMove34), (target43, maskMove35), (target47, maskMove36), (target67, maskMove37), (target71, maskMove38), (target67, maskMove39), (target71, maskMove40), (target95, maskMove41), (target97, maskMove42), (target49, maskMove43), (target59, maskMove44), (target74, maskMove45), (target78, maskMove46), (target74, maskMove47), (target78, maskMove48), (target100, maskMove49), (target104, maskMove50), (target75, maskMove51), (target79, maskMove52), (target101, maskMove53), (target105, maskMove54), (target101, maskMove55), (target105, maskMove56), (target115, maskMove57), (target121, maskMove58)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-490327) 33554432, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove26), (target33, maskMove59), (target37, maskMove28), (target44, maskMove60), (target46, maskMove30), (target44, maskMove61), (target46, maskMove32), (target68, maskMove62), (target70, maskMove34), (target45, maskMove63), (target47, maskMove36), (target69, maskMove64), (target71, maskMove38), (target69, maskMove65), (target71, maskMove40), (target96, maskMove66), (target97, maskMove42), (target52, maskMove67), (target59, maskMove44), (target76, maskMove68), (target78, maskMove46), (target76, maskMove69), (target78, maskMove48), (target102, maskMove70), (target104, maskMove50), (target77, maskMove71), (target79, maskMove52), (target103, maskMove72), (target105, maskMove54), (target103, maskMove73), (target105, maskMove56), (target120, maskMove74), (target121, maskMove58)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-125001) 67108864, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove75), (target40, maskMove76), (target42, maskMove29), (target44, maskMove60), (target46, maskMove30), (target64, maskMove77), (target66, maskMove33), (target68, maskMove62), (target70, maskMove34), (target65, maskMove78), (target67, maskMove37), (target69, maskMove64), (target71, maskMove38), (target94, maskMove79), (target95, maskMove41), (target96, maskMove66), (target97, maskMove42), (target72, maskMove80), (target74, maskMove45), (target76, maskMove68), (target78, maskMove46), (target98, maskMove81), (target100, maskMove49), (target102, maskMove70), (target104, maskMove50), (target99, maskMove82), (target101, maskMove53), (target103, maskMove72), (target105, maskMove54), (target114, maskMove83), (target115, maskMove57), (target120, maskMove74), (target121, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-125001) 67108864, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-296197) 16777216, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove26), (target41, maskMove84), (target43, maskMove35), (target45, maskMove63), (target47, maskMove36), (target65, maskMove78), (target67, maskMove37), (target69, maskMove64), (target71, maskMove38), (target65, maskMove85), (target67, maskMove39), (target69, maskMove65), (target71, maskMove40), (target94, maskMove79), (target95, maskMove41), (target96, maskMove66), (target97, maskMove42), (target73, maskMove86), (target75, maskMove51), (target77, maskMove71), (target79, maskMove52), (target99, maskMove82), (target101, maskMove53), (target103, maskMove72), (target105, maskMove54), (target99, maskMove87), (target101, maskMove55), (target103, maskMove73), (target105, maskMove56), (target114, maskMove83), (target115, maskMove57), (target120, maskMove74), (target121, maskMove58)]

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
  replayPatternAt 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-444121) 67108864, #[(⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove26), (target48, maskMove88), (target49, maskMove43), (target52, maskMove67), (target59, maskMove44), (target72, maskMove80), (target74, maskMove45), (target76, maskMove68), (target78, maskMove46), (target72, maskMove89), (target74, maskMove47), (target76, maskMove69), (target78, maskMove48), (target98, maskMove81), (target100, maskMove49), (target102, maskMove70), (target104, maskMove50), (target73, maskMove86), (target75, maskMove51), (target77, maskMove71), (target79, maskMove52), (target99, maskMove82), (target101, maskMove53), (target103, maskMove72), (target105, maskMove54), (target99, maskMove87), (target101, maskMove55), (target103, maskMove73), (target105, maskMove56), (target114, maskMove83), (target115, maskMove57), (target120, maskMove74), (target121, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (1937888450701730636500308849283809137) 48576533260022579878717058408018608128, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove90), (target34, maskMove91), (target38, maskMove92), (target53, maskMove93), (target60, maskMove94), (target55, maskMove95), (target62, maskMove96), (target82, maskMove97), (target89, maskMove98), (target55, maskMove99), (target62, maskMove100), (target82, maskMove101), (target89, maskMove102), (target85, maskMove103), (target92, maskMove104), (target108, maskMove105), (target116, maskMove106), (target55, maskMove107), (target62, maskMove108), (target82, maskMove109), (target89, maskMove110), (target85, maskMove111), (target92, maskMove112), (target108, maskMove113), (target116, maskMove114), (target85, maskMove115), (target92, maskMove116), (target108, maskMove117), (target116, maskMove118), (target111, maskMove119), (target119, maskMove120), (target123, maskMove121), (target126, maskMove122)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-885202470583818612600513630049) 20282409603651670423947251286016, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove90), (target36, maskMove123), (target38, maskMove92), (target57, maskMove124), (target60, maskMove94), (target58, maskMove125), (target62, maskMove96), (target87, maskMove126), (target89, maskMove98), (target58, maskMove127), (target62, maskMove100), (target87, maskMove128), (target89, maskMove102), (target88, maskMove129), (target92, maskMove104), (target112, maskMove130), (target116, maskMove106), (target58, maskMove131), (target62, maskMove108), (target87, maskMove132), (target89, maskMove110), (target88, maskMove133), (target92, maskMove112), (target112, maskMove134), (target116, maskMove114), (target88, maskMove135), (target92, maskMove116), (target112, maskMove136), (target116, maskMove118), (target113, maskMove137), (target119, maskMove120), (target125, maskMove138), (target126, maskMove122)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-3153086512936056933557846488187548145) 48576533260022579878717058408018608128, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove90), (target50, maskMove139), (target53, maskMove93), (target57, maskMove124), (target60, maskMove94), (target80, maskMove140), (target82, maskMove97), (target87, maskMove126), (target89, maskMove98), (target80, maskMove141), (target82, maskMove101), (target87, maskMove128), (target89, maskMove102), (target106, maskMove142), (target108, maskMove105), (target112, maskMove130), (target116, maskMove106), (target80, maskMove143), (target82, maskMove109), (target87, maskMove132), (target89, maskMove110), (target106, maskMove144), (target108, maskMove113), (target112, maskMove134), (target116, maskMove114), (target106, maskMove145), (target108, maskMove117), (target112, maskMove136), (target116, maskMove118), (target122, maskMove146), (target123, maskMove121), (target125, maskMove138), (target126, maskMove122)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1327898993087417453650900966741822379) 48576533260022579878717058408018608128, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove147), (target51, maskMove148), (target55, maskMove95), (target58, maskMove125), (target62, maskMove96), (target80, maskMove140), (target82, maskMove97), (target87, maskMove126), (target89, maskMove98), (target81, maskMove149), (target85, maskMove103), (target88, maskMove129), (target92, maskMove104), (target106, maskMove142), (target108, maskMove105), (target112, maskMove130), (target116, maskMove106), (target81, maskMove150), (target85, maskMove111), (target88, maskMove133), (target92, maskMove112), (target106, maskMove144), (target108, maskMove113), (target112, maskMove134), (target116, maskMove114), (target107, maskMove151), (target111, maskMove119), (target113, maskMove137), (target119, maskMove120), (target122, maskMove146), (target123, maskMove121), (target125, maskMove138), (target126, maskMove122)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-917251) 33554432, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def row14 : WeightedRow := ⟨mkRat (-917251) 33554432, #[(⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (226773794467482527718331751656669849) 13856374333745918986868891555570122752, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove90), (target35, maskMove91), (target39, maskMove92), (target54, maskMove93), (target61, maskMove94), (target54, maskMove95), (target61, maskMove96), (target83, maskMove97), (target90, maskMove98), (target56, maskMove99), (target63, maskMove100), (target84, maskMove101), (target91, maskMove102), (target84, maskMove103), (target91, maskMove104), (target109, maskMove105), (target117, maskMove106), (target56, maskMove107), (target63, maskMove108), (target84, maskMove109), (target91, maskMove110), (target84, maskMove111), (target91, maskMove112), (target109, maskMove113), (target117, maskMove114), (target86, maskMove115), (target93, maskMove116), (target110, maskMove117), (target118, maskMove118), (target110, maskMove119), (target118, maskMove120), (target124, maskMove121), (target127, maskMove122)]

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

end EN.Certificate.ReplayDegreeRows.Rows03248
