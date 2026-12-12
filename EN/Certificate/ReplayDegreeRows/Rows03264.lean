module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2014
  destination := 1022
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 2046
  destination := 2046
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18398
  destination := 3966
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 18430
  destination := 4094
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133086
  destination := 3966
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 133118
  destination := 4094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149470
  destination := 8126
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 149502
  destination := 8190
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 526334
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 542686
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 542718
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657374
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 673790
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050590
  destination := 3966
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1050622
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1066974
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1067006
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1181662
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1181694
  destination := 8190
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198046
  destination := 16318
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1198078
  destination := 16382
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1574910
  destination := 8190
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591262
  destination := 16318
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1591294
  destination := 16382
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1705950
  destination := 16318
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1722366
  destination := 32703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 17374
  destination := 3962
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 17406
  destination := 3966
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 148446
  destination := 8124
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 148478
  destination := 8126
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 541662
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 541694
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 672734
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 672766
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1065950
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1065982
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1197022
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1197054
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1590238
  destination := 16316
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1590270
  destination := 16318
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1721310
  destination := 32700
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1721342
  destination := 32701
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 525278
  destination := 3962
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 525310
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 656382
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1573854
  destination := 8124
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1573886
  destination := 8126
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1704958
  destination := 16318
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1022
  destination := 1022
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 132094
  destination := 3966
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1049598
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1180670
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 132062
  destination := 3962
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1180638
  destination := 8124
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133118
  destination := 4094
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1181694
  destination := 8190
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 149470
  destination := 8126
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1198046
  destination := 16318
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 4, 3, 5, 6, 1], #[1, 6, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 5, 4, 2, 6, 3], #[1, 0, 4, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys510.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (1022 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (1022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (2046 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (2046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (4094 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (4094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (8190 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (8190 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (32700 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (32700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (32701 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (32701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (32703 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (32703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-555899599536561643816638615900859657) 6928187166872959493434445777785061376, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target11, maskMove1), (target12, maskMove2), (target28, maskMove3), (target30, maskMove4), (target28, maskMove5), (target30, maskMove6), (target53, maskMove7), (target56, maskMove8), (target29, maskMove9), (target33, maskMove10), (target54, maskMove11), (target57, maskMove12), (target54, maskMove13), (target57, maskMove14), (target77, maskMove15), (target79, maskMove16), (target29, maskMove17), (target33, maskMove18), (target54, maskMove19), (target57, maskMove20), (target54, maskMove21), (target57, maskMove22), (target77, maskMove23), (target79, maskMove24), (target55, maskMove25), (target61, maskMove26), (target78, maskMove27), (target80, maskMove28), (target78, maskMove29), (target80, maskMove30), (target91, maskMove31), (target92, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-18958460923526141126419629203748685) 1732046791718239873358611444446265344, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove33), (target15, maskMove34), (target21, maskMove35), (target28, maskMove3), (target30, maskMove4), (target36, maskMove36), (target44, maskMove37), (target53, maskMove7), (target56, maskMove8), (target37, maskMove38), (target45, maskMove39), (target54, maskMove11), (target57, maskMove12), (target64, maskMove40), (target70, maskMove41), (target77, maskMove15), (target79, maskMove16), (target37, maskMove42), (target45, maskMove43), (target54, maskMove19), (target57, maskMove20), (target64, maskMove44), (target70, maskMove45), (target77, maskMove23), (target79, maskMove24), (target65, maskMove46), (target71, maskMove47), (target78, maskMove27), (target80, maskMove28), (target85, maskMove48), (target88, maskMove49), (target91, maskMove31), (target92, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-91819) 8388608, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-274017966174042606519759083116508203) 3464093583436479746717222888892530688, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove50), (target18, maskMove51), (target24, maskMove52), (target29, maskMove9), (target33, maskMove10), (target37, maskMove38), (target45, maskMove39), (target54, maskMove11), (target57, maskMove12), (target37, maskMove53), (target45, maskMove54), (target54, maskMove13), (target57, maskMove14), (target64, maskMove40), (target70, maskMove41), (target77, maskMove15), (target79, maskMove16), (target41, maskMove55), (target49, maskMove56), (target55, maskMove25), (target61, maskMove26), (target65, maskMove46), (target71, maskMove47), (target78, maskMove27), (target80, maskMove28), (target65, maskMove57), (target71, maskMove58), (target78, maskMove29), (target80, maskMove30), (target85, maskMove48), (target88, maskMove49), (target91, maskMove31), (target92, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-5308469) 67108864, #[(⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-230507950761100411543398880161) 20282409603651670423947251286016, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove59), (target9, maskMove60), (target13, maskMove2), (target22, maskMove35), (target31, maskMove4), (target26, maskMove61), (target34, maskMove6), (target46, maskMove37), (target58, maskMove8), (target26, maskMove52), (target34, maskMove10), (target46, maskMove39), (target58, maskMove12), (target51, maskMove54), (target62, maskMove14), (target72, maskMove41), (target81, maskMove16), (target26, maskMove62), (target34, maskMove18), (target46, maskMove43), (target58, maskMove20), (target51, maskMove63), (target62, maskMove22), (target72, maskMove45), (target81, maskMove24), (target51, maskMove56), (target62, maskMove26), (target72, maskMove47), (target81, maskMove28), (target76, maskMove58), (target84, maskMove30), (target89, maskMove49), (target93, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-762687) 67108864, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-69799196282976762849171300572591117) 6928187166872959493434445777785061376, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target16, maskMove34), (target22, maskMove35), (target22, maskMove3), (target31, maskMove4), (target38, maskMove36), (target46, maskMove37), (target46, maskMove7), (target58, maskMove8), (target38, maskMove38), (target46, maskMove39), (target46, maskMove11), (target58, maskMove12), (target66, maskMove40), (target72, maskMove41), (target72, maskMove15), (target81, maskMove16), (target38, maskMove42), (target46, maskMove43), (target46, maskMove19), (target58, maskMove20), (target66, maskMove44), (target72, maskMove45), (target72, maskMove23), (target81, maskMove24), (target66, maskMove46), (target72, maskMove47), (target72, maskMove27), (target81, maskMove28), (target86, maskMove48), (target89, maskMove49), (target89, maskMove31), (target93, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-9058504521038059972818889712375579) 659827349225996142231851978836672512, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove64), (target19, maskMove65), (target26, maskMove61), (target26, maskMove5), (target34, maskMove6), (target38, maskMove36), (target46, maskMove37), (target46, maskMove7), (target58, maskMove8), (target42, maskMove53), (target51, maskMove54), (target51, maskMove13), (target62, maskMove14), (target66, maskMove40), (target72, maskMove41), (target72, maskMove15), (target81, maskMove16), (target42, maskMove66), (target51, maskMove63), (target51, maskMove21), (target62, maskMove22), (target66, maskMove44), (target72, maskMove45), (target72, maskMove23), (target81, maskMove24), (target69, maskMove57), (target76, maskMove58), (target76, maskMove29), (target84, maskMove30), (target86, maskMove48), (target89, maskMove49), (target89, maskMove31), (target93, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-921309) 67108864, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def row10 : WeightedRow := ⟨mkRat (-921309) 67108864, #[(⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8190, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (487238171330262858640171784793) 20282409603651670423947251286016, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove67), (target10, maskMove60), (target14, maskMove2), (target23, maskMove35), (target32, maskMove4), (target25, maskMove61), (target32, maskMove68), (target47, maskMove37), (target59, maskMove8), (target27, maskMove52), (target35, maskMove10), (target48, maskMove39), (target60, maskMove12), (target50, maskMove54), (target60, maskMove69), (target73, maskMove41), (target82, maskMove16), (target27, maskMove62), (target35, maskMove18), (target48, maskMove43), (target60, maskMove20), (target50, maskMove63), (target60, maskMove70), (target73, maskMove45), (target82, maskMove24), (target52, maskMove56), (target63, maskMove26), (target74, maskMove47), (target83, maskMove28), (target75, maskMove58), (target83, maskMove71), (target90, maskMove49), (target94, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (1612135) 67108864, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove67), (target10, maskMove60), (target14, maskMove2), (target23, maskMove35), (target32, maskMove4), (target25, maskMove61), (target32, maskMove68), (target47, maskMove37), (target59, maskMove8), (target27, maskMove52), (target35, maskMove10), (target48, maskMove39), (target60, maskMove12), (target50, maskMove54), (target60, maskMove69), (target73, maskMove41), (target82, maskMove16), (target27, maskMove62), (target35, maskMove18), (target48, maskMove43), (target60, maskMove20), (target50, maskMove63), (target60, maskMove70), (target73, maskMove45), (target82, maskMove24), (target52, maskMove56), (target63, maskMove26), (target74, maskMove47), (target83, maskMove28), (target75, maskMove58), (target83, maskMove71), (target90, maskMove49), (target94, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-67004648451298288956245770877) 2535301200456458802993406410752, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove67), (target17, maskMove34), (target23, maskMove35), (target25, maskMove3), (target32, maskMove4), (target39, maskMove36), (target47, maskMove37), (target47, maskMove72), (target59, maskMove8), (target40, maskMove38), (target48, maskMove39), (target50, maskMove11), (target60, maskMove12), (target67, maskMove40), (target73, maskMove41), (target73, maskMove73), (target82, maskMove16), (target40, maskMove42), (target48, maskMove43), (target50, maskMove19), (target60, maskMove20), (target67, maskMove44), (target73, maskMove45), (target73, maskMove74), (target82, maskMove24), (target68, maskMove46), (target74, maskMove47), (target75, maskMove27), (target83, maskMove28), (target87, maskMove48), (target90, maskMove49), (target90, maskMove75), (target94, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-443399) 16777216, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove67), (target17, maskMove34), (target23, maskMove35), (target25, maskMove3), (target32, maskMove4), (target39, maskMove36), (target47, maskMove37), (target47, maskMove72), (target59, maskMove8), (target40, maskMove38), (target48, maskMove39), (target50, maskMove11), (target60, maskMove12), (target67, maskMove40), (target73, maskMove41), (target73, maskMove73), (target82, maskMove16), (target40, maskMove42), (target48, maskMove43), (target50, maskMove19), (target60, maskMove20), (target67, maskMove44), (target73, maskMove45), (target73, maskMove74), (target82, maskMove24), (target68, maskMove46), (target74, maskMove47), (target75, maskMove27), (target83, maskMove28), (target87, maskMove48), (target90, maskMove49), (target90, maskMove75), (target94, maskMove32)]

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
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2395699614475736255063126237909) 20282409603651670423947251286016, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove50), (target20, maskMove51), (target27, maskMove52), (target27, maskMove76), (target35, maskMove10), (target40, maskMove38), (target48, maskMove39), (target50, maskMove11), (target60, maskMove12), (target40, maskMove77), (target50, maskMove54), (target48, maskMove13), (target60, maskMove69), (target67, maskMove40), (target73, maskMove41), (target73, maskMove73), (target82, maskMove16), (target43, maskMove55), (target52, maskMove56), (target52, maskMove78), (target63, maskMove26), (target68, maskMove46), (target74, maskMove47), (target75, maskMove27), (target83, maskMove28), (target68, maskMove79), (target75, maskMove58), (target74, maskMove29), (target83, maskMove71), (target87, maskMove48), (target90, maskMove49), (target90, maskMove75), (target94, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03264
