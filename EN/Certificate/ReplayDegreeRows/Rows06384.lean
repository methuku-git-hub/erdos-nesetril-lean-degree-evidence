module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys13 : List PatternKey := [⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (2550 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (2550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (3054 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (3054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (6823 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (6823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (6894 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (6894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7150 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39532 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39532 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39548 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39548 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39654 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39662 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39662 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39918 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39918 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (41964 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (41964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (41966 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (41966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (43894 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (43894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48045 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48108 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48563 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48564 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48565 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48567 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48572 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48573 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48575 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[125]? = some ⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[126]? = some ⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[129]? = some ⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[134]? = some ⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys635[39]? = some ⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[178]? = some ⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[37]? = some ⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[44]? = some ⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[45]? = some ⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[46]? = some ⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[47]? = some ⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[48]? = some ⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[51]? = some ⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[52]? = some ⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[150]? = some ⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[90]? = some ⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[86]? = some ⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[2]? = some ⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[109]? = some ⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[96]? = some ⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[97]? = some ⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[232]? = some ⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[95]? = some ⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[4]? = some ⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[4]? = some ⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[4]? = some ⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[5]? = some ⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[6]? = some ⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[4]? = some ⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (237155) 67108864, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove0), (target48, maskMove1), (target63, maskMove2), (target52, maskMove3), (target66, maskMove4), (target70, maskMove5), (target80, maskMove6), (target75, maskMove7), (target85, maskMove8), (target71, maskMove9), (target81, maskMove10), (target77, maskMove11), (target86, maskMove12), (target90, maskMove13), (target98, maskMove14), (target94, maskMove15), (target102, maskMove16), (target104, maskMove17), (target106, maskMove18), (target109, maskMove19), (target111, maskMove20), (target114, maskMove21), (target118, maskMove22), (target122, maskMove23), (target125, maskMove24), (target115, maskMove25), (target119, maskMove26), (target123, maskMove27), (target126, maskMove28), (target129, maskMove29), (target132, maskMove30), (target135, maskMove31), (target137, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-4299475) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove33), (target4, maskMove34), (target14, maskMove35), (target14, maskMove36), (target19, maskMove37), (target15, maskMove38), (target20, maskMove39), (target20, maskMove40), (target24, maskMove41), (target25, maskMove42), (target26, maskMove43), (target26, maskMove44), (target29, maskMove45), (target28, maskMove46), (target31, maskMove47), (target31, maskMove48), (target33, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-6432075) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove33), (target10, maskMove50), (target15, maskMove38), (target18, maskMove51), (target20, maskMove39), (target18, maskMove52), (target20, maskMove40), (target23, maskMove53), (target24, maskMove41), (target27, maskMove54), (target28, maskMove46), (target30, maskMove55), (target31, maskMove47), (target30, maskMove56), (target31, maskMove48), (target32, maskMove57), (target33, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-184037) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove58), (target5, maskMove59), (target14, maskMove35), (target16, maskMove60), (target19, maskMove37), (target18, maskMove51), (target20, maskMove39), (target23, maskMove53), (target24, maskMove41), (target21, maskMove61), (target26, maskMove43), (target22, maskMove62), (target29, maskMove45), (target30, maskMove55), (target31, maskMove47), (target32, maskMove57), (target33, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-184037) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1704811) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove33), (target17, maskMove63), (target25, maskMove42), (target21, maskMove61), (target26, maskMove43), (target21, maskMove64), (target26, maskMove44), (target22, maskMove62), (target29, maskMove45), (target27, maskMove54), (target28, maskMove46), (target30, maskMove55), (target31, maskMove47), (target30, maskMove56), (target31, maskMove48), (target32, maskMove57), (target33, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-961521) 33554432, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove0), (target34, maskMove65), (target37, maskMove66), (target41, maskMove67), (target44, maskMove68), (target41, maskMove69), (target44, maskMove70), (target55, maskMove71), (target58, maskMove72), (target49, maskMove73), (target64, maskMove74), (target73, maskMove75), (target83, maskMove76), (target73, maskMove77), (target83, maskMove78), (target92, maskMove79), (target100, maskMove80), (target62, maskMove2), (target67, maskMove4), (target82, maskMove6), (target87, maskMove8), (target82, maskMove10), (target87, maskMove12), (target99, maskMove14), (target103, maskMove16), (target107, maskMove18), (target112, maskMove20), (target120, maskMove22), (target127, maskMove24), (target120, maskMove26), (target127, maskMove28), (target133, maskMove30), (target138, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-656579) 8388608, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove0), (target36, maskMove81), (target37, maskMove66), (target43, maskMove82), (target44, maskMove68), (target43, maskMove83), (target44, maskMove70), (target57, maskMove84), (target58, maskMove72), (target60, maskMove85), (target64, maskMove74), (target78, maskMove86), (target83, maskMove76), (target78, maskMove87), (target83, maskMove78), (target96, maskMove88), (target100, maskMove80), (target51, maskMove3), (target67, maskMove4), (target76, maskMove7), (target87, maskMove8), (target76, maskMove11), (target87, maskMove12), (target95, maskMove15), (target103, maskMove16), (target110, maskMove19), (target112, maskMove20), (target124, maskMove23), (target127, maskMove24), (target124, maskMove27), (target127, maskMove28), (target136, maskMove31), (target138, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (390051) 67108864, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove89), (target39, maskMove90), (target41, maskMove67), (target43, maskMove82), (target44, maskMove68), (target53, maskMove91), (target55, maskMove71), (target57, maskMove84), (target58, maskMove72), (target68, maskMove92), (target73, maskMove75), (target78, maskMove86), (target83, maskMove76), (target88, maskMove93), (target92, maskMove79), (target96, maskMove88), (target100, maskMove80), (target72, maskMove5), (target82, maskMove6), (target76, maskMove7), (target87, maskMove8), (target91, maskMove13), (target99, maskMove14), (target95, maskMove15), (target103, maskMove16), (target116, maskMove21), (target120, maskMove22), (target124, maskMove23), (target127, maskMove24), (target130, maskMove29), (target133, maskMove30), (target136, maskMove31), (target138, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (390051) 67108864, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2044699) 33554432, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove0), (target46, maskMove94), (target49, maskMove73), (target60, maskMove85), (target64, maskMove74), (target68, maskMove92), (target73, maskMove75), (target78, maskMove86), (target83, maskMove76), (target68, maskMove95), (target73, maskMove77), (target78, maskMove87), (target83, maskMove78), (target88, maskMove93), (target92, maskMove79), (target96, maskMove88), (target100, maskMove80), (target105, maskMove17), (target107, maskMove18), (target110, maskMove19), (target112, maskMove20), (target116, maskMove21), (target120, maskMove22), (target124, maskMove23), (target127, maskMove24), (target116, maskMove25), (target120, maskMove26), (target124, maskMove27), (target127, maskMove28), (target130, maskMove29), (target133, maskMove30), (target136, maskMove31), (target138, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-464523) 67108864, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove0), (target47, maskMove1), (target62, maskMove2), (target51, maskMove3), (target67, maskMove4), (target72, maskMove5), (target82, maskMove6), (target76, maskMove7), (target87, maskMove8), (target72, maskMove9), (target82, maskMove10), (target76, maskMove11), (target87, maskMove12), (target91, maskMove13), (target99, maskMove14), (target95, maskMove15), (target103, maskMove16), (target105, maskMove17), (target107, maskMove18), (target110, maskMove19), (target112, maskMove20), (target116, maskMove21), (target120, maskMove22), (target124, maskMove23), (target127, maskMove24), (target116, maskMove25), (target120, maskMove26), (target124, maskMove27), (target127, maskMove28), (target130, maskMove29), (target133, maskMove30), (target136, maskMove31), (target138, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-2671047) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove96), (target35, maskMove65), (target38, maskMove66), (target42, maskMove67), (target45, maskMove68), (target42, maskMove69), (target45, maskMove70), (target56, maskMove71), (target59, maskMove72), (target50, maskMove73), (target65, maskMove74), (target74, maskMove75), (target84, maskMove76), (target74, maskMove77), (target84, maskMove78), (target93, maskMove79), (target101, maskMove80), (target61, maskMove2), (target65, maskMove4), (target79, maskMove6), (target84, maskMove8), (target79, maskMove10), (target84, maskMove12), (target97, maskMove14), (target101, maskMove16), (target108, maskMove18), (target113, maskMove20), (target121, maskMove22), (target128, maskMove24), (target121, maskMove26), (target128, maskMove28), (target134, maskMove30), (target139, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2671047) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove96), (target35, maskMove65), (target38, maskMove66), (target42, maskMove67), (target45, maskMove68), (target42, maskMove69), (target45, maskMove70), (target56, maskMove71), (target59, maskMove72), (target50, maskMove73), (target65, maskMove74), (target74, maskMove75), (target84, maskMove76), (target74, maskMove77), (target84, maskMove78), (target93, maskMove79), (target101, maskMove80), (target61, maskMove2), (target65, maskMove4), (target79, maskMove6), (target84, maskMove8), (target79, maskMove10), (target84, maskMove12), (target97, maskMove14), (target101, maskMove16), (target108, maskMove18), (target113, maskMove20), (target121, maskMove22), (target128, maskMove24), (target121, maskMove26), (target128, maskMove28), (target134, maskMove30), (target139, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-4221325) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove97), (target40, maskMove90), (target42, maskMove67), (target42, maskMove82), (target45, maskMove68), (target54, maskMove91), (target56, maskMove71), (target56, maskMove84), (target59, maskMove72), (target69, maskMove92), (target74, maskMove75), (target79, maskMove86), (target84, maskMove76), (target89, maskMove93), (target93, maskMove79), (target97, maskMove88), (target101, maskMove80), (target69, maskMove5), (target79, maskMove6), (target74, maskMove7), (target84, maskMove8), (target89, maskMove13), (target97, maskMove14), (target93, maskMove15), (target101, maskMove16), (target117, maskMove21), (target121, maskMove22), (target121, maskMove23), (target128, maskMove24), (target131, maskMove29), (target134, maskMove30), (target134, maskMove31), (target139, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-4221325) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06384
