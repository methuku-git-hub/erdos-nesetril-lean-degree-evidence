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

namespace EN.Certificate.ReplayDegreeRows.Rows03280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 525278
  destination := 3962
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 525310
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 526302
  destination := 3966
  witness := ⟨#[1, 0, 5, 4, 2, 6, 3], #[1, 0, 4, 6, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 526334
  destination := 4094
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 541662
  destination := 8124
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 541694
  destination := 8126
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 542686
  destination := 8126
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 542718
  destination := 8190
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 656350
  destination := 8124
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 656382
  destination := 8126
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 657374
  destination := 8126
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 657406
  destination := 8190
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 672734
  destination := 16316
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 672766
  destination := 16318
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 673758
  destination := 16318
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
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
  source := 1573854
  destination := 8124
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1573886
  destination := 8126
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1574878
  destination := 8126
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1574910
  destination := 8190
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1590238
  destination := 16316
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1590270
  destination := 16318
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1591262
  destination := 16318
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1591294
  destination := 16382
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1704926
  destination := 16316
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1704958
  destination := 16318
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1705950
  destination := 16318
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1705982
  destination := 16382
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1721310
  destination := 32700
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1721342
  destination := 32701
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722334
  destination := 32701
  witness := ⟨#[2, 0, 4, 3, 5, 6, 1], #[1, 6, 0, 3, 2, 4, 5]⟩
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
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 2047
  destination := 2047
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 17407
  destination := 3967
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 18431
  destination := 4095
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 132095
  destination := 3967
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 133119
  destination := 4095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 148479
  destination := 8127
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 149503
  destination := 8191
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 525311
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 526335
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 541695
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 542719
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 656383
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 657407
  destination := 8191
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 672767
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 673791
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1049599
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1050623
  destination := 4095
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1065983
  destination := 8127
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067007
  destination := 8191
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1180671
  destination := 8127
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1181695
  destination := 8191
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1197055
  destination := 16319
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1198079
  destination := 16383
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1573887
  destination := 8127
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1574911
  destination := 8191
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1590271
  destination := 16319
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1591295
  destination := 16383
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1704959
  destination := 16319
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1705983
  destination := 16383
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1721343
  destination := 32703
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1722367
  destination := 32767
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 17375
  destination := 3963
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18399
  destination := 3967
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 148447
  destination := 8125
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 149471
  destination := 8127
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 541663
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 542687
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 4, 6, 2], #[1, 0, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 672735
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 673759
  destination := 16319
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1065951
  destination := 8125
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1066975
  destination := 8127
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1197023
  destination := 16317
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1198047
  destination := 16319
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1590239
  destination := 16317
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591263
  destination := 16319
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1721311
  destination := 32701
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722335
  destination := 32703
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 2015
  destination := 1023
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133087
  destination := 3967
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526303
  destination := 3967
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657375
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050591
  destination := 3967
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1181663
  destination := 8127
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1574879
  destination := 8127
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1705951
  destination := 16319
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 132063
  destination := 3963
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 656351
  destination := 8125
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1180639
  destination := 8125
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1704927
  destination := 16317
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys510.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys511.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (1023 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (1023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (2047 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (2047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (3963 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (3963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (3967 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (3967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (4094 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (4094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (4095 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (4095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (8125 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (8125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (8127 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (8127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (8190 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (8190 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (8191 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (8191 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (32700 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (32700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (32701 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (32701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (32703 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (32703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (32767 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (32767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[8]? = some ⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-7926707) 67108864, #[(⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target18, maskMove1), (target23, maskMove2), (target23, maskMove3), (target33, maskMove4), (target39, maskMove5), (target45, maskMove6), (target46, maskMove7), (target57, maskMove8), (target39, maskMove9), (target46, maskMove10), (target45, maskMove11), (target57, maskMove12), (target64, maskMove13), (target70, maskMove14), (target70, maskMove15), (target82, maskMove16), (target40, maskMove17), (target47, maskMove18), (target47, maskMove19), (target58, maskMove20), (target65, maskMove21), (target71, maskMove22), (target72, maskMove23), (target83, maskMove24), (target65, maskMove25), (target72, maskMove26), (target71, maskMove27), (target83, maskMove28), (target89, maskMove29), (target93, maskMove30), (target93, maskMove31), (target99, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-184041) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove33), (target10, maskMove34), (target15, maskMove35), (target24, maskMove36), (target34, maskMove37), (target24, maskMove38), (target34, maskMove39), (target48, maskMove40), (target59, maskMove41), (target24, maskMove42), (target34, maskMove43), (target48, maskMove44), (target59, maskMove45), (target48, maskMove46), (target59, maskMove47), (target73, maskMove48), (target84, maskMove49), (target24, maskMove50), (target34, maskMove51), (target48, maskMove52), (target59, maskMove53), (target48, maskMove54), (target59, maskMove55), (target73, maskMove56), (target84, maskMove57), (target48, maskMove58), (target59, maskMove59), (target73, maskMove60), (target84, maskMove61), (target73, maskMove62), (target84, maskMove63), (target94, maskMove64), (target100, maskMove65)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-184041) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove66), (target19, maskMove67), (target24, maskMove36), (target24, maskMove68), (target34, maskMove37), (target41, maskMove69), (target48, maskMove40), (target48, maskMove70), (target59, maskMove41), (target41, maskMove71), (target48, maskMove44), (target48, maskMove72), (target59, maskMove45), (target66, maskMove73), (target73, maskMove48), (target73, maskMove74), (target84, maskMove49), (target41, maskMove75), (target48, maskMove52), (target48, maskMove76), (target59, maskMove53), (target66, maskMove77), (target73, maskMove56), (target73, maskMove78), (target84, maskMove57), (target66, maskMove79), (target73, maskMove60), (target73, maskMove80), (target84, maskMove61), (target90, maskMove81), (target94, maskMove64), (target94, maskMove82), (target100, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def row5 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def row6 : WeightedRow := ⟨mkRat (30051) 67108864, #[(⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 8191, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (639501) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove83), (target11, maskMove34), (target16, maskMove35), (target25, maskMove36), (target35, maskMove37), (target26, maskMove38), (target36, maskMove39), (target49, maskMove40), (target60, maskMove41), (target26, maskMove42), (target36, maskMove43), (target49, maskMove44), (target60, maskMove45), (target50, maskMove46), (target61, maskMove47), (target74, maskMove48), (target85, maskMove49), (target26, maskMove50), (target36, maskMove51), (target49, maskMove52), (target60, maskMove53), (target50, maskMove54), (target61, maskMove55), (target74, maskMove56), (target85, maskMove57), (target50, maskMove58), (target61, maskMove59), (target74, maskMove60), (target85, maskMove61), (target75, maskMove62), (target86, maskMove63), (target95, maskMove64), (target101, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-23845) 8388608, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove83), (target12, maskMove84), (target16, maskMove35), (target27, maskMove68), (target35, maskMove37), (target28, maskMove85), (target36, maskMove39), (target51, maskMove70), (target60, maskMove41), (target28, maskMove86), (target36, maskMove43), (target51, maskMove72), (target60, maskMove45), (target52, maskMove87), (target61, maskMove47), (target76, maskMove74), (target85, maskMove49), (target28, maskMove88), (target36, maskMove51), (target51, maskMove76), (target60, maskMove53), (target52, maskMove89), (target61, maskMove55), (target76, maskMove78), (target85, maskMove57), (target52, maskMove90), (target61, maskMove59), (target76, maskMove80), (target85, maskMove61), (target77, maskMove91), (target86, maskMove63), (target96, maskMove82), (target101, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (125541) 33554432, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove83), (target20, maskMove67), (target25, maskMove36), (target27, maskMove68), (target35, maskMove37), (target42, maskMove69), (target49, maskMove40), (target51, maskMove70), (target60, maskMove41), (target42, maskMove71), (target49, maskMove44), (target51, maskMove72), (target60, maskMove45), (target67, maskMove73), (target74, maskMove48), (target76, maskMove74), (target85, maskMove49), (target42, maskMove75), (target49, maskMove52), (target51, maskMove76), (target60, maskMove53), (target67, maskMove77), (target74, maskMove56), (target76, maskMove78), (target85, maskMove57), (target67, maskMove79), (target74, maskMove60), (target76, maskMove80), (target85, maskMove61), (target91, maskMove81), (target95, maskMove64), (target96, maskMove82), (target101, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-13549) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove92), (target21, maskMove93), (target26, maskMove38), (target28, maskMove85), (target36, maskMove39), (target42, maskMove69), (target49, maskMove40), (target51, maskMove70), (target60, maskMove41), (target43, maskMove94), (target50, maskMove46), (target52, maskMove87), (target61, maskMove47), (target67, maskMove73), (target74, maskMove48), (target76, maskMove74), (target85, maskMove49), (target43, maskMove95), (target50, maskMove54), (target52, maskMove89), (target61, maskMove55), (target67, maskMove77), (target74, maskMove56), (target76, maskMove78), (target85, maskMove57), (target68, maskMove96), (target75, maskMove62), (target77, maskMove91), (target86, maskMove63), (target91, maskMove81), (target95, maskMove64), (target96, maskMove82), (target101, maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (-13549) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def row12 : WeightedRow := ⟨mkRat (-13549) 67108864, #[(⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (509169) 67108864, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove83), (target13, maskMove34), (target17, maskMove35), (target29, maskMove36), (target37, maskMove37), (target30, maskMove38), (target38, maskMove39), (target53, maskMove40), (target62, maskMove41), (target30, maskMove42), (target38, maskMove43), (target53, maskMove44), (target62, maskMove45), (target54, maskMove46), (target63, maskMove47), (target78, maskMove48), (target87, maskMove49), (target30, maskMove50), (target38, maskMove51), (target53, maskMove52), (target62, maskMove53), (target54, maskMove54), (target63, maskMove55), (target78, maskMove56), (target87, maskMove57), (target54, maskMove58), (target63, maskMove59), (target78, maskMove60), (target87, maskMove61), (target79, maskMove62), (target88, maskMove63), (target97, maskMove64), (target102, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-720057) 67108864, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove83), (target14, maskMove84), (target17, maskMove35), (target31, maskMove68), (target37, maskMove37), (target32, maskMove85), (target38, maskMove39), (target55, maskMove70), (target62, maskMove41), (target32, maskMove86), (target38, maskMove43), (target55, maskMove72), (target62, maskMove45), (target56, maskMove87), (target63, maskMove47), (target80, maskMove74), (target87, maskMove49), (target32, maskMove88), (target38, maskMove51), (target55, maskMove76), (target62, maskMove53), (target56, maskMove89), (target63, maskMove55), (target80, maskMove78), (target87, maskMove57), (target56, maskMove90), (target63, maskMove59), (target80, maskMove80), (target87, maskMove61), (target81, maskMove91), (target88, maskMove63), (target98, maskMove82), (target102, maskMove65)]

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
  replayPatternAt 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (1081435) 67108864, #[(⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove83), (target22, maskMove67), (target29, maskMove36), (target31, maskMove68), (target37, maskMove37), (target44, maskMove69), (target53, maskMove40), (target55, maskMove70), (target62, maskMove41), (target44, maskMove71), (target53, maskMove44), (target55, maskMove72), (target62, maskMove45), (target69, maskMove73), (target78, maskMove48), (target80, maskMove74), (target87, maskMove49), (target44, maskMove75), (target53, maskMove52), (target55, maskMove76), (target62, maskMove53), (target69, maskMove77), (target78, maskMove56), (target80, maskMove78), (target87, maskMove57), (target69, maskMove79), (target78, maskMove60), (target80, maskMove80), (target87, maskMove61), (target92, maskMove81), (target97, maskMove64), (target98, maskMove82), (target102, maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03280
