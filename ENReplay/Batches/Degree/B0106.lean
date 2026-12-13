module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761
public import ENReplay.Keys.P026
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P054

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133592
  destination := 6826
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-527209) 16777216, #[(⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06047, maskMove0), (EN.Certificate.SharedKeys.v18003, maskMove1), (EN.Certificate.SharedKeys.v18629, maskMove2), (EN.Certificate.SharedKeys.v19398, maskMove3), (EN.Certificate.SharedKeys.v19543, maskMove4), (EN.Certificate.SharedKeys.v22668, maskMove5), (EN.Certificate.SharedKeys.v22906, maskMove6), (EN.Certificate.SharedKeys.v23211, maskMove7), (EN.Certificate.SharedKeys.v23272, maskMove8), (EN.Certificate.SharedKeys.v24689, maskMove9), (EN.Certificate.SharedKeys.v25862, maskMove10), (EN.Certificate.SharedKeys.v26534, maskMove11), (EN.Certificate.SharedKeys.v26765, maskMove12), (EN.Certificate.SharedKeys.v30412, maskMove13), (EN.Certificate.SharedKeys.v30452, maskMove14), (EN.Certificate.SharedKeys.v30886, maskMove15), (EN.Certificate.SharedKeys.v30935, maskMove16), (EN.Certificate.SharedKeys.v27411, maskMove17), (EN.Certificate.SharedKeys.v28270, maskMove18), (EN.Certificate.SharedKeys.v27532, maskMove19), (EN.Certificate.SharedKeys.v28337, maskMove20), (EN.Certificate.SharedKeys.v31305, maskMove21), (EN.Certificate.SharedKeys.v31345, maskMove22), (EN.Certificate.SharedKeys.v31645, maskMove23), (EN.Certificate.SharedKeys.v31694, maskMove24), (EN.Certificate.SharedKeys.v32154, maskMove25), (EN.Certificate.SharedKeys.v32206, maskMove26), (EN.Certificate.SharedKeys.v32261, maskMove27), (EN.Certificate.SharedKeys.v32327, maskMove28), (EN.Certificate.SharedKeys.v32366, maskMove29), (EN.Certificate.SharedKeys.v32414, maskMove30), (EN.Certificate.SharedKeys.v32462, maskMove31), (EN.Certificate.SharedKeys.v32520, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1216291) 67108864, #[(⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06046, maskMove0), (EN.Certificate.SharedKeys.v21641, maskMove33), (EN.Certificate.SharedKeys.v22077, maskMove34), (EN.Certificate.SharedKeys.v24168, maskMove35), (EN.Certificate.SharedKeys.v24284, maskMove36), (EN.Certificate.SharedKeys.v24676, maskMove37), (EN.Certificate.SharedKeys.v25854, maskMove38), (EN.Certificate.SharedKeys.v26519, maskMove39), (EN.Certificate.SharedKeys.v26750, maskMove40), (EN.Certificate.SharedKeys.v24689, maskMove9), (EN.Certificate.SharedKeys.v25862, maskMove10), (EN.Certificate.SharedKeys.v26534, maskMove11), (EN.Certificate.SharedKeys.v26765, maskMove12), (EN.Certificate.SharedKeys.v30412, maskMove13), (EN.Certificate.SharedKeys.v30452, maskMove14), (EN.Certificate.SharedKeys.v30886, maskMove15), (EN.Certificate.SharedKeys.v30935, maskMove16), (EN.Certificate.SharedKeys.v23499, maskMove41), (EN.Certificate.SharedKeys.v32053, maskMove42), (EN.Certificate.SharedKeys.v32080, maskMove43), (EN.Certificate.SharedKeys.v32124, maskMove44), (EN.Certificate.SharedKeys.v32152, maskMove45), (EN.Certificate.SharedKeys.v32203, maskMove46), (EN.Certificate.SharedKeys.v32258, maskMove47), (EN.Certificate.SharedKeys.v32324, maskMove48), (EN.Certificate.SharedKeys.v32154, maskMove25), (EN.Certificate.SharedKeys.v32206, maskMove26), (EN.Certificate.SharedKeys.v32261, maskMove27), (EN.Certificate.SharedKeys.v32327, maskMove28), (EN.Certificate.SharedKeys.v32366, maskMove29), (EN.Certificate.SharedKeys.v32414, maskMove30), (EN.Certificate.SharedKeys.v32462, maskMove31), (EN.Certificate.SharedKeys.v32520, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-103529) 8388608, #[(⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06045, maskMove0), (EN.Certificate.SharedKeys.v22048, maskMove49), (EN.Certificate.SharedKeys.v25130, maskMove50), (EN.Certificate.SharedKeys.v24548, maskMove51), (EN.Certificate.SharedKeys.v25162, maskMove52), (EN.Certificate.SharedKeys.v27400, maskMove53), (EN.Certificate.SharedKeys.v28263, maskMove54), (EN.Certificate.SharedKeys.v27517, maskMove55), (EN.Certificate.SharedKeys.v28320, maskMove56), (EN.Certificate.SharedKeys.v27411, maskMove17), (EN.Certificate.SharedKeys.v28270, maskMove18), (EN.Certificate.SharedKeys.v27532, maskMove19), (EN.Certificate.SharedKeys.v28337, maskMove20), (EN.Certificate.SharedKeys.v31305, maskMove21), (EN.Certificate.SharedKeys.v31345, maskMove22), (EN.Certificate.SharedKeys.v31645, maskMove23), (EN.Certificate.SharedKeys.v31694, maskMove24), (EN.Certificate.SharedKeys.v23499, maskMove41), (EN.Certificate.SharedKeys.v32053, maskMove42), (EN.Certificate.SharedKeys.v32080, maskMove43), (EN.Certificate.SharedKeys.v32124, maskMove44), (EN.Certificate.SharedKeys.v32152, maskMove45), (EN.Certificate.SharedKeys.v32203, maskMove46), (EN.Certificate.SharedKeys.v32258, maskMove47), (EN.Certificate.SharedKeys.v32324, maskMove48), (EN.Certificate.SharedKeys.v32154, maskMove25), (EN.Certificate.SharedKeys.v32206, maskMove26), (EN.Certificate.SharedKeys.v32261, maskMove27), (EN.Certificate.SharedKeys.v32327, maskMove28), (EN.Certificate.SharedKeys.v32366, maskMove29), (EN.Certificate.SharedKeys.v32414, maskMove30), (EN.Certificate.SharedKeys.v32462, maskMove31), (EN.Certificate.SharedKeys.v32520, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2160269) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00412, maskMove57), (EN.Certificate.SharedKeys.v00944, maskMove58), (EN.Certificate.SharedKeys.v01621, maskMove59), (EN.Certificate.SharedKeys.v01621, maskMove60), (EN.Certificate.SharedKeys.v02362, maskMove61), (EN.Certificate.SharedKeys.v02427, maskMove62), (EN.Certificate.SharedKeys.v02927, maskMove63), (EN.Certificate.SharedKeys.v02927, maskMove64), (EN.Certificate.SharedKeys.v03465, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-593889) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00403, maskMove66), (EN.Certificate.SharedKeys.v01239, maskMove67), (EN.Certificate.SharedKeys.v01621, maskMove59), (EN.Certificate.SharedKeys.v02150, maskMove68), (EN.Certificate.SharedKeys.v02362, maskMove61), (EN.Certificate.SharedKeys.v02623, maskMove69), (EN.Certificate.SharedKeys.v02927, maskMove63), (EN.Certificate.SharedKeys.v03219, maskMove70), (EN.Certificate.SharedKeys.v03465, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-593889) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-83707) 4194304, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00400, maskMove57), (EN.Certificate.SharedKeys.v01843, maskMove71), (EN.Certificate.SharedKeys.v02427, maskMove62), (EN.Certificate.SharedKeys.v02623, maskMove69), (EN.Certificate.SharedKeys.v02927, maskMove63), (EN.Certificate.SharedKeys.v02623, maskMove72), (EN.Certificate.SharedKeys.v02927, maskMove64), (EN.Certificate.SharedKeys.v03219, maskMove70), (EN.Certificate.SharedKeys.v03465, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-946657) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01834, maskMove73), (EN.Certificate.SharedKeys.v06056, maskMove74), (EN.Certificate.SharedKeys.v12320, maskMove75), (EN.Certificate.SharedKeys.v07250, maskMove76), (EN.Certificate.SharedKeys.v12374, maskMove77), (EN.Certificate.SharedKeys.v09538, maskMove78), (EN.Certificate.SharedKeys.v12546, maskMove79), (EN.Certificate.SharedKeys.v09908, maskMove80), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v09538, maskMove82), (EN.Certificate.SharedKeys.v12546, maskMove83), (EN.Certificate.SharedKeys.v09908, maskMove84), (EN.Certificate.SharedKeys.v12673, maskMove85), (EN.Certificate.SharedKeys.v12800, maskMove86), (EN.Certificate.SharedKeys.v12961, maskMove87), (EN.Certificate.SharedKeys.v13109, maskMove88), (EN.Certificate.SharedKeys.v13320, maskMove89)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1654853) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01840, maskMove73), (EN.Certificate.SharedKeys.v04753, maskMove90), (EN.Certificate.SharedKeys.v06070, maskMove91), (EN.Certificate.SharedKeys.v07131, maskMove92), (EN.Certificate.SharedKeys.v08657, maskMove93), (EN.Certificate.SharedKeys.v07131, maskMove94), (EN.Certificate.SharedKeys.v08657, maskMove95), (EN.Certificate.SharedKeys.v11944, maskMove96), (EN.Certificate.SharedKeys.v12020, maskMove97), (EN.Certificate.SharedKeys.v07250, maskMove76), (EN.Certificate.SharedKeys.v12374, maskMove77), (EN.Certificate.SharedKeys.v09908, maskMove80), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v09908, maskMove84), (EN.Certificate.SharedKeys.v12673, maskMove85), (EN.Certificate.SharedKeys.v13109, maskMove88), (EN.Certificate.SharedKeys.v13320, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-208917) 33554432, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01836, maskMove98), (EN.Certificate.SharedKeys.v05173, maskMove99), (EN.Certificate.SharedKeys.v06208, maskMove100), (EN.Certificate.SharedKeys.v07131, maskMove92), (EN.Certificate.SharedKeys.v08657, maskMove93), (EN.Certificate.SharedKeys.v08539, maskMove101), (EN.Certificate.SharedKeys.v09089, maskMove102), (EN.Certificate.SharedKeys.v11944, maskMove96), (EN.Certificate.SharedKeys.v12020, maskMove97), (EN.Certificate.SharedKeys.v09538, maskMove78), (EN.Certificate.SharedKeys.v12546, maskMove79), (EN.Certificate.SharedKeys.v09908, maskMove80), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v12800, maskMove86), (EN.Certificate.SharedKeys.v12961, maskMove87), (EN.Certificate.SharedKeys.v13109, maskMove88), (EN.Certificate.SharedKeys.v13320, maskMove89)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-208917) 33554432, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1085071) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01844, maskMove73), (EN.Certificate.SharedKeys.v04493, maskMove103), (EN.Certificate.SharedKeys.v06070, maskMove91), (EN.Certificate.SharedKeys.v06208, maskMove100), (EN.Certificate.SharedKeys.v08657, maskMove93), (EN.Certificate.SharedKeys.v06208, maskMove104), (EN.Certificate.SharedKeys.v08657, maskMove95), (EN.Certificate.SharedKeys.v09089, maskMove102), (EN.Certificate.SharedKeys.v12020, maskMove97), (EN.Certificate.SharedKeys.v12320, maskMove75), (EN.Certificate.SharedKeys.v12374, maskMove77), (EN.Certificate.SharedKeys.v12546, maskMove79), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v12546, maskMove83), (EN.Certificate.SharedKeys.v12673, maskMove85), (EN.Certificate.SharedKeys.v12961, maskMove87), (EN.Certificate.SharedKeys.v13320, maskMove89)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1626631) 67108864, #[(⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06056, maskMove0), (EN.Certificate.SharedKeys.v16524, maskMove105), (EN.Certificate.SharedKeys.v17292, maskMove106), (EN.Certificate.SharedKeys.v18631, maskMove107), (EN.Certificate.SharedKeys.v19544, maskMove108), (EN.Certificate.SharedKeys.v18631, maskMove2), (EN.Certificate.SharedKeys.v19544, maskMove4), (EN.Certificate.SharedKeys.v22909, maskMove6), (EN.Certificate.SharedKeys.v23273, maskMove8), (EN.Certificate.SharedKeys.v22068, maskMove34), (EN.Certificate.SharedKeys.v24286, maskMove36), (EN.Certificate.SharedKeys.v25856, maskMove109), (EN.Certificate.SharedKeys.v26758, maskMove40), (EN.Certificate.SharedKeys.v25856, maskMove10), (EN.Certificate.SharedKeys.v26758, maskMove12), (EN.Certificate.SharedKeys.v30453, maskMove14), (EN.Certificate.SharedKeys.v30936, maskMove16), (EN.Certificate.SharedKeys.v25132, maskMove50), (EN.Certificate.SharedKeys.v25171, maskMove52), (EN.Certificate.SharedKeys.v28272, maskMove54), (EN.Certificate.SharedKeys.v28339, maskMove56), (EN.Certificate.SharedKeys.v28272, maskMove18), (EN.Certificate.SharedKeys.v28339, maskMove20), (EN.Certificate.SharedKeys.v31346, maskMove22), (EN.Certificate.SharedKeys.v31695, maskMove24), (EN.Certificate.SharedKeys.v32054, maskMove42), (EN.Certificate.SharedKeys.v32125, maskMove44), (EN.Certificate.SharedKeys.v32207, maskMove46), (EN.Certificate.SharedKeys.v32328, maskMove48), (EN.Certificate.SharedKeys.v32207, maskMove26), (EN.Certificate.SharedKeys.v32328, maskMove28), (EN.Certificate.SharedKeys.v32415, maskMove30), (EN.Certificate.SharedKeys.v32521, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-132595) 16777216, #[(⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06055, maskMove0), (EN.Certificate.SharedKeys.v16729, maskMove110), (EN.Certificate.SharedKeys.v17292, maskMove106), (EN.Certificate.SharedKeys.v19400, maskMove111), (EN.Certificate.SharedKeys.v19544, maskMove108), (EN.Certificate.SharedKeys.v19400, maskMove3), (EN.Certificate.SharedKeys.v19544, maskMove4), (EN.Certificate.SharedKeys.v23213, maskMove7), (EN.Certificate.SharedKeys.v23273, maskMove8), (EN.Certificate.SharedKeys.v24159, maskMove35), (EN.Certificate.SharedKeys.v24286, maskMove36), (EN.Certificate.SharedKeys.v26527, maskMove39), (EN.Certificate.SharedKeys.v26758, maskMove40), (EN.Certificate.SharedKeys.v26527, maskMove11), (EN.Certificate.SharedKeys.v26758, maskMove12), (EN.Certificate.SharedKeys.v30887, maskMove15), (EN.Certificate.SharedKeys.v30936, maskMove16), (EN.Certificate.SharedKeys.v24549, maskMove112), (EN.Certificate.SharedKeys.v25171, maskMove52), (EN.Certificate.SharedKeys.v27534, maskMove55), (EN.Certificate.SharedKeys.v28339, maskMove56), (EN.Certificate.SharedKeys.v27534, maskMove19), (EN.Certificate.SharedKeys.v28339, maskMove20), (EN.Certificate.SharedKeys.v31646, maskMove23), (EN.Certificate.SharedKeys.v31695, maskMove24), (EN.Certificate.SharedKeys.v32057, maskMove113), (EN.Certificate.SharedKeys.v32125, maskMove44), (EN.Certificate.SharedKeys.v32262, maskMove47), (EN.Certificate.SharedKeys.v32328, maskMove48), (EN.Certificate.SharedKeys.v32262, maskMove27), (EN.Certificate.SharedKeys.v32328, maskMove28), (EN.Certificate.SharedKeys.v32463, maskMove31), (EN.Certificate.SharedKeys.v32521, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-96491) 4194304, #[(⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06054, maskMove114), (EN.Certificate.SharedKeys.v18016, maskMove115), (EN.Certificate.SharedKeys.v18631, maskMove107), (EN.Certificate.SharedKeys.v19400, maskMove111), (EN.Certificate.SharedKeys.v19544, maskMove108), (EN.Certificate.SharedKeys.v22671, maskMove5), (EN.Certificate.SharedKeys.v22909, maskMove6), (EN.Certificate.SharedKeys.v23213, maskMove7), (EN.Certificate.SharedKeys.v23273, maskMove8), (EN.Certificate.SharedKeys.v24701, maskMove37), (EN.Certificate.SharedKeys.v25856, maskMove109), (EN.Certificate.SharedKeys.v26527, maskMove39), (EN.Certificate.SharedKeys.v26758, maskMove40), (EN.Certificate.SharedKeys.v30413, maskMove13), (EN.Certificate.SharedKeys.v30453, maskMove14), (EN.Certificate.SharedKeys.v30887, maskMove15), (EN.Certificate.SharedKeys.v30936, maskMove16), (EN.Certificate.SharedKeys.v27403, maskMove116), (EN.Certificate.SharedKeys.v28272, maskMove54), (EN.Certificate.SharedKeys.v27534, maskMove55), (EN.Certificate.SharedKeys.v28339, maskMove56), (EN.Certificate.SharedKeys.v31306, maskMove21), (EN.Certificate.SharedKeys.v31346, maskMove22), (EN.Certificate.SharedKeys.v31646, maskMove23), (EN.Certificate.SharedKeys.v31695, maskMove24), (EN.Certificate.SharedKeys.v32128, maskMove45), (EN.Certificate.SharedKeys.v32207, maskMove46), (EN.Certificate.SharedKeys.v32262, maskMove47), (EN.Certificate.SharedKeys.v32328, maskMove48), (EN.Certificate.SharedKeys.v32367, maskMove29), (EN.Certificate.SharedKeys.v32415, maskMove30), (EN.Certificate.SharedKeys.v32463, maskMove31), (EN.Certificate.SharedKeys.v32521, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-96491) 4194304, #[(⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1912447) 33554432, #[(⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06053, maskMove0), (EN.Certificate.SharedKeys.v21627, maskMove1), (EN.Certificate.SharedKeys.v22068, maskMove2), (EN.Certificate.SharedKeys.v24159, maskMove3), (EN.Certificate.SharedKeys.v24286, maskMove4), (EN.Certificate.SharedKeys.v24701, maskMove5), (EN.Certificate.SharedKeys.v25856, maskMove6), (EN.Certificate.SharedKeys.v26527, maskMove7), (EN.Certificate.SharedKeys.v26758, maskMove8), (EN.Certificate.SharedKeys.v24701, maskMove9), (EN.Certificate.SharedKeys.v25856, maskMove10), (EN.Certificate.SharedKeys.v26527, maskMove11), (EN.Certificate.SharedKeys.v26758, maskMove12), (EN.Certificate.SharedKeys.v30413, maskMove13), (EN.Certificate.SharedKeys.v30453, maskMove14), (EN.Certificate.SharedKeys.v30887, maskMove15), (EN.Certificate.SharedKeys.v30936, maskMove16), (EN.Certificate.SharedKeys.v23482, maskMove17), (EN.Certificate.SharedKeys.v32054, maskMove18), (EN.Certificate.SharedKeys.v32057, maskMove19), (EN.Certificate.SharedKeys.v32125, maskMove20), (EN.Certificate.SharedKeys.v32128, maskMove21), (EN.Certificate.SharedKeys.v32207, maskMove22), (EN.Certificate.SharedKeys.v32262, maskMove23), (EN.Certificate.SharedKeys.v32328, maskMove24), (EN.Certificate.SharedKeys.v32128, maskMove25), (EN.Certificate.SharedKeys.v32207, maskMove26), (EN.Certificate.SharedKeys.v32262, maskMove27), (EN.Certificate.SharedKeys.v32328, maskMove28), (EN.Certificate.SharedKeys.v32367, maskMove29), (EN.Certificate.SharedKeys.v32415, maskMove30), (EN.Certificate.SharedKeys.v32463, maskMove31), (EN.Certificate.SharedKeys.v32521, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-43237) 524288, #[(⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06052, maskMove0), (EN.Certificate.SharedKeys.v22039, maskMove33), (EN.Certificate.SharedKeys.v25132, maskMove34), (EN.Certificate.SharedKeys.v24549, maskMove35), (EN.Certificate.SharedKeys.v25171, maskMove36), (EN.Certificate.SharedKeys.v27403, maskMove37), (EN.Certificate.SharedKeys.v28272, maskMove38), (EN.Certificate.SharedKeys.v27534, maskMove39), (EN.Certificate.SharedKeys.v28339, maskMove40), (EN.Certificate.SharedKeys.v27403, maskMove41), (EN.Certificate.SharedKeys.v28272, maskMove42), (EN.Certificate.SharedKeys.v27534, maskMove43), (EN.Certificate.SharedKeys.v28339, maskMove44), (EN.Certificate.SharedKeys.v31306, maskMove45), (EN.Certificate.SharedKeys.v31346, maskMove46), (EN.Certificate.SharedKeys.v31646, maskMove47), (EN.Certificate.SharedKeys.v31695, maskMove48), (EN.Certificate.SharedKeys.v23482, maskMove17), (EN.Certificate.SharedKeys.v32054, maskMove18), (EN.Certificate.SharedKeys.v32057, maskMove19), (EN.Certificate.SharedKeys.v32125, maskMove20), (EN.Certificate.SharedKeys.v32128, maskMove21), (EN.Certificate.SharedKeys.v32207, maskMove22), (EN.Certificate.SharedKeys.v32262, maskMove23), (EN.Certificate.SharedKeys.v32328, maskMove24), (EN.Certificate.SharedKeys.v32128, maskMove25), (EN.Certificate.SharedKeys.v32207, maskMove26), (EN.Certificate.SharedKeys.v32262, maskMove27), (EN.Certificate.SharedKeys.v32328, maskMove28), (EN.Certificate.SharedKeys.v32367, maskMove29), (EN.Certificate.SharedKeys.v32415, maskMove30), (EN.Certificate.SharedKeys.v32463, maskMove31), (EN.Certificate.SharedKeys.v32521, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2799209) 16777216, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00436, maskMove49), (EN.Certificate.SharedKeys.v00972, maskMove50), (EN.Certificate.SharedKeys.v01637, maskMove51), (EN.Certificate.SharedKeys.v01637, maskMove52), (EN.Certificate.SharedKeys.v02373, maskMove53), (EN.Certificate.SharedKeys.v02484, maskMove54), (EN.Certificate.SharedKeys.v02982, maskMove55), (EN.Certificate.SharedKeys.v02982, maskMove56), (EN.Certificate.SharedKeys.v03493, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (4332101) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00427, maskMove58), (EN.Certificate.SharedKeys.v01220, maskMove59), (EN.Certificate.SharedKeys.v01637, maskMove51), (EN.Certificate.SharedKeys.v02166, maskMove60), (EN.Certificate.SharedKeys.v02373, maskMove53), (EN.Certificate.SharedKeys.v02678, maskMove61), (EN.Certificate.SharedKeys.v02982, maskMove55), (EN.Certificate.SharedKeys.v03247, maskMove62), (EN.Certificate.SharedKeys.v03493, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (4332101) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2911557) 8388608, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00424, maskMove49), (EN.Certificate.SharedKeys.v01896, maskMove63), (EN.Certificate.SharedKeys.v02484, maskMove54), (EN.Certificate.SharedKeys.v02678, maskMove61), (EN.Certificate.SharedKeys.v02982, maskMove55), (EN.Certificate.SharedKeys.v02678, maskMove64), (EN.Certificate.SharedKeys.v02982, maskMove56), (EN.Certificate.SharedKeys.v03247, maskMove62), (EN.Certificate.SharedKeys.v03493, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1039965) 33554432, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01887, maskMove65), (EN.Certificate.SharedKeys.v06062, maskMove66), (EN.Certificate.SharedKeys.v12324, maskMove67), (EN.Certificate.SharedKeys.v07273, maskMove68), (EN.Certificate.SharedKeys.v12385, maskMove69), (EN.Certificate.SharedKeys.v09557, maskMove70), (EN.Certificate.SharedKeys.v12561, maskMove71), (EN.Certificate.SharedKeys.v09929, maskMove72), (EN.Certificate.SharedKeys.v12691, maskMove73), (EN.Certificate.SharedKeys.v09557, maskMove74), (EN.Certificate.SharedKeys.v12561, maskMove75), (EN.Certificate.SharedKeys.v09929, maskMove76), (EN.Certificate.SharedKeys.v12691, maskMove77), (EN.Certificate.SharedKeys.v12816, maskMove78), (EN.Certificate.SharedKeys.v12980, maskMove79), (EN.Certificate.SharedKeys.v13125, maskMove80), (EN.Certificate.SharedKeys.v13339, maskMove81)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-458423) 33554432, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01893, maskMove65), (EN.Certificate.SharedKeys.v04778, maskMove82), (EN.Certificate.SharedKeys.v06101, maskMove83), (EN.Certificate.SharedKeys.v07145, maskMove84), (EN.Certificate.SharedKeys.v08706, maskMove85), (EN.Certificate.SharedKeys.v07145, maskMove86), (EN.Certificate.SharedKeys.v08706, maskMove87), (EN.Certificate.SharedKeys.v11960, maskMove88), (EN.Certificate.SharedKeys.v12057, maskMove89), (EN.Certificate.SharedKeys.v07273, maskMove68), (EN.Certificate.SharedKeys.v12385, maskMove69), (EN.Certificate.SharedKeys.v09929, maskMove72), (EN.Certificate.SharedKeys.v12691, maskMove73), (EN.Certificate.SharedKeys.v09929, maskMove76), (EN.Certificate.SharedKeys.v12691, maskMove77), (EN.Certificate.SharedKeys.v13125, maskMove80), (EN.Certificate.SharedKeys.v13339, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-785215) 67108864, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01889, maskMove90), (EN.Certificate.SharedKeys.v05124, maskMove91), (EN.Certificate.SharedKeys.v06236, maskMove92), (EN.Certificate.SharedKeys.v07145, maskMove84), (EN.Certificate.SharedKeys.v08706, maskMove85), (EN.Certificate.SharedKeys.v08551, maskMove93), (EN.Certificate.SharedKeys.v09106, maskMove94), (EN.Certificate.SharedKeys.v11960, maskMove88), (EN.Certificate.SharedKeys.v12057, maskMove89), (EN.Certificate.SharedKeys.v09557, maskMove70), (EN.Certificate.SharedKeys.v12561, maskMove71), (EN.Certificate.SharedKeys.v09929, maskMove72), (EN.Certificate.SharedKeys.v12691, maskMove73), (EN.Certificate.SharedKeys.v12816, maskMove78), (EN.Certificate.SharedKeys.v12980, maskMove79), (EN.Certificate.SharedKeys.v13125, maskMove80), (EN.Certificate.SharedKeys.v13339, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-785215) 67108864, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-216727) 67108864, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01897, maskMove65), (EN.Certificate.SharedKeys.v04510, maskMove95), (EN.Certificate.SharedKeys.v06101, maskMove83), (EN.Certificate.SharedKeys.v06236, maskMove92), (EN.Certificate.SharedKeys.v08706, maskMove85), (EN.Certificate.SharedKeys.v06236, maskMove96), (EN.Certificate.SharedKeys.v08706, maskMove87), (EN.Certificate.SharedKeys.v09106, maskMove94), (EN.Certificate.SharedKeys.v12057, maskMove89), (EN.Certificate.SharedKeys.v12324, maskMove67), (EN.Certificate.SharedKeys.v12385, maskMove69), (EN.Certificate.SharedKeys.v12561, maskMove71), (EN.Certificate.SharedKeys.v12691, maskMove73), (EN.Certificate.SharedKeys.v12561, maskMove75), (EN.Certificate.SharedKeys.v12691, maskMove77), (EN.Certificate.SharedKeys.v12980, maskMove79), (EN.Certificate.SharedKeys.v13339, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-135449) 33554432, #[(⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06062, maskMove0), (EN.Certificate.SharedKeys.v16525, maskMove97), (EN.Certificate.SharedKeys.v17294, maskMove98), (EN.Certificate.SharedKeys.v18630, maskMove99), (EN.Certificate.SharedKeys.v19546, maskMove100), (EN.Certificate.SharedKeys.v18630, maskMove101), (EN.Certificate.SharedKeys.v19546, maskMove102), (EN.Certificate.SharedKeys.v22910, maskMove103), (EN.Certificate.SharedKeys.v23275, maskMove104), (EN.Certificate.SharedKeys.v22071, maskMove2), (EN.Certificate.SharedKeys.v24288, maskMove4), (EN.Certificate.SharedKeys.v25859, maskMove6), (EN.Certificate.SharedKeys.v26761, maskMove8), (EN.Certificate.SharedKeys.v25859, maskMove10), (EN.Certificate.SharedKeys.v26761, maskMove12), (EN.Certificate.SharedKeys.v30454, maskMove14), (EN.Certificate.SharedKeys.v30937, maskMove16), (EN.Certificate.SharedKeys.v25134, maskMove34), (EN.Certificate.SharedKeys.v25175, maskMove36), (EN.Certificate.SharedKeys.v28275, maskMove38), (EN.Certificate.SharedKeys.v28344, maskMove40), (EN.Certificate.SharedKeys.v28275, maskMove42), (EN.Certificate.SharedKeys.v28344, maskMove44), (EN.Certificate.SharedKeys.v31347, maskMove46), (EN.Certificate.SharedKeys.v31696, maskMove48), (EN.Certificate.SharedKeys.v32055, maskMove18), (EN.Certificate.SharedKeys.v32126, maskMove20), (EN.Certificate.SharedKeys.v32208, maskMove22), (EN.Certificate.SharedKeys.v32329, maskMove24), (EN.Certificate.SharedKeys.v32208, maskMove26), (EN.Certificate.SharedKeys.v32329, maskMove28), (EN.Certificate.SharedKeys.v32416, maskMove30), (EN.Certificate.SharedKeys.v32522, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1102741) 67108864, #[(⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06061, maskMove0), (EN.Certificate.SharedKeys.v16733, maskMove105), (EN.Certificate.SharedKeys.v17294, maskMove98), (EN.Certificate.SharedKeys.v19401, maskMove106), (EN.Certificate.SharedKeys.v19546, maskMove100), (EN.Certificate.SharedKeys.v19401, maskMove107), (EN.Certificate.SharedKeys.v19546, maskMove102), (EN.Certificate.SharedKeys.v23214, maskMove108), (EN.Certificate.SharedKeys.v23275, maskMove104), (EN.Certificate.SharedKeys.v24163, maskMove3), (EN.Certificate.SharedKeys.v24288, maskMove4), (EN.Certificate.SharedKeys.v26530, maskMove7), (EN.Certificate.SharedKeys.v26761, maskMove8), (EN.Certificate.SharedKeys.v26530, maskMove11), (EN.Certificate.SharedKeys.v26761, maskMove12), (EN.Certificate.SharedKeys.v30889, maskMove15), (EN.Certificate.SharedKeys.v30937, maskMove16), (EN.Certificate.SharedKeys.v24554, maskMove35), (EN.Certificate.SharedKeys.v25175, maskMove36), (EN.Certificate.SharedKeys.v27538, maskMove39), (EN.Certificate.SharedKeys.v28344, maskMove40), (EN.Certificate.SharedKeys.v27538, maskMove43), (EN.Certificate.SharedKeys.v28344, maskMove44), (EN.Certificate.SharedKeys.v31648, maskMove47), (EN.Certificate.SharedKeys.v31696, maskMove48), (EN.Certificate.SharedKeys.v32064, maskMove19), (EN.Certificate.SharedKeys.v32126, maskMove20), (EN.Certificate.SharedKeys.v32263, maskMove23), (EN.Certificate.SharedKeys.v32329, maskMove24), (EN.Certificate.SharedKeys.v32263, maskMove27), (EN.Certificate.SharedKeys.v32329, maskMove28), (EN.Certificate.SharedKeys.v32464, maskMove31), (EN.Certificate.SharedKeys.v32522, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (19565) 33554432, #[(⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06060, maskMove109), (EN.Certificate.SharedKeys.v18002, maskMove110), (EN.Certificate.SharedKeys.v18630, maskMove99), (EN.Certificate.SharedKeys.v19401, maskMove106), (EN.Certificate.SharedKeys.v19546, maskMove100), (EN.Certificate.SharedKeys.v22672, maskMove111), (EN.Certificate.SharedKeys.v22910, maskMove103), (EN.Certificate.SharedKeys.v23214, maskMove108), (EN.Certificate.SharedKeys.v23275, maskMove104), (EN.Certificate.SharedKeys.v24686, maskMove5), (EN.Certificate.SharedKeys.v25859, maskMove6), (EN.Certificate.SharedKeys.v26530, maskMove7), (EN.Certificate.SharedKeys.v26761, maskMove8), (EN.Certificate.SharedKeys.v30415, maskMove13), (EN.Certificate.SharedKeys.v30454, maskMove14), (EN.Certificate.SharedKeys.v30889, maskMove15), (EN.Certificate.SharedKeys.v30937, maskMove16), (EN.Certificate.SharedKeys.v27406, maskMove37), (EN.Certificate.SharedKeys.v28275, maskMove38), (EN.Certificate.SharedKeys.v27538, maskMove39), (EN.Certificate.SharedKeys.v28344, maskMove40), (EN.Certificate.SharedKeys.v31308, maskMove45), (EN.Certificate.SharedKeys.v31347, maskMove46), (EN.Certificate.SharedKeys.v31648, maskMove47), (EN.Certificate.SharedKeys.v31696, maskMove48), (EN.Certificate.SharedKeys.v32134, maskMove21), (EN.Certificate.SharedKeys.v32208, maskMove22), (EN.Certificate.SharedKeys.v32263, maskMove23), (EN.Certificate.SharedKeys.v32329, maskMove24), (EN.Certificate.SharedKeys.v32368, maskMove29), (EN.Certificate.SharedKeys.v32416, maskMove30), (EN.Certificate.SharedKeys.v32464, maskMove31), (EN.Certificate.SharedKeys.v32522, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (19565) 33554432, #[(⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (502997) 67108864, #[(⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06059, maskMove0), (EN.Certificate.SharedKeys.v21631, maskMove1), (EN.Certificate.SharedKeys.v22071, maskMove2), (EN.Certificate.SharedKeys.v24163, maskMove3), (EN.Certificate.SharedKeys.v24288, maskMove4), (EN.Certificate.SharedKeys.v24686, maskMove5), (EN.Certificate.SharedKeys.v25859, maskMove6), (EN.Certificate.SharedKeys.v26530, maskMove7), (EN.Certificate.SharedKeys.v26761, maskMove8), (EN.Certificate.SharedKeys.v24686, maskMove9), (EN.Certificate.SharedKeys.v25859, maskMove10), (EN.Certificate.SharedKeys.v26530, maskMove11), (EN.Certificate.SharedKeys.v26761, maskMove12), (EN.Certificate.SharedKeys.v30415, maskMove13), (EN.Certificate.SharedKeys.v30454, maskMove14), (EN.Certificate.SharedKeys.v30889, maskMove15), (EN.Certificate.SharedKeys.v30937, maskMove16), (EN.Certificate.SharedKeys.v23486, maskMove17), (EN.Certificate.SharedKeys.v32055, maskMove18), (EN.Certificate.SharedKeys.v32064, maskMove19), (EN.Certificate.SharedKeys.v32126, maskMove20), (EN.Certificate.SharedKeys.v32134, maskMove21), (EN.Certificate.SharedKeys.v32208, maskMove22), (EN.Certificate.SharedKeys.v32263, maskMove23), (EN.Certificate.SharedKeys.v32329, maskMove24), (EN.Certificate.SharedKeys.v32134, maskMove25), (EN.Certificate.SharedKeys.v32208, maskMove26), (EN.Certificate.SharedKeys.v32263, maskMove27), (EN.Certificate.SharedKeys.v32329, maskMove28), (EN.Certificate.SharedKeys.v32368, maskMove29), (EN.Certificate.SharedKeys.v32416, maskMove30), (EN.Certificate.SharedKeys.v32464, maskMove31), (EN.Certificate.SharedKeys.v32522, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1618173) 67108864, #[(⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06058, maskMove0), (EN.Certificate.SharedKeys.v22042, maskMove1), (EN.Certificate.SharedKeys.v25134, maskMove2), (EN.Certificate.SharedKeys.v24554, maskMove3), (EN.Certificate.SharedKeys.v25175, maskMove4), (EN.Certificate.SharedKeys.v27406, maskMove5), (EN.Certificate.SharedKeys.v28275, maskMove6), (EN.Certificate.SharedKeys.v27538, maskMove7), (EN.Certificate.SharedKeys.v28344, maskMove8), (EN.Certificate.SharedKeys.v27406, maskMove9), (EN.Certificate.SharedKeys.v28275, maskMove10), (EN.Certificate.SharedKeys.v27538, maskMove11), (EN.Certificate.SharedKeys.v28344, maskMove12), (EN.Certificate.SharedKeys.v31308, maskMove13), (EN.Certificate.SharedKeys.v31347, maskMove14), (EN.Certificate.SharedKeys.v31648, maskMove15), (EN.Certificate.SharedKeys.v31696, maskMove16), (EN.Certificate.SharedKeys.v23486, maskMove17), (EN.Certificate.SharedKeys.v32055, maskMove18), (EN.Certificate.SharedKeys.v32064, maskMove19), (EN.Certificate.SharedKeys.v32126, maskMove20), (EN.Certificate.SharedKeys.v32134, maskMove21), (EN.Certificate.SharedKeys.v32208, maskMove22), (EN.Certificate.SharedKeys.v32263, maskMove23), (EN.Certificate.SharedKeys.v32329, maskMove24), (EN.Certificate.SharedKeys.v32134, maskMove25), (EN.Certificate.SharedKeys.v32208, maskMove26), (EN.Certificate.SharedKeys.v32263, maskMove27), (EN.Certificate.SharedKeys.v32329, maskMove28), (EN.Certificate.SharedKeys.v32368, maskMove29), (EN.Certificate.SharedKeys.v32416, maskMove30), (EN.Certificate.SharedKeys.v32464, maskMove31), (EN.Certificate.SharedKeys.v32522, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-827149) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00071, maskMove33), (EN.Certificate.SharedKeys.v00459, maskMove34), (EN.Certificate.SharedKeys.v00585, maskMove35), (EN.Certificate.SharedKeys.v00585, maskMove36), (EN.Certificate.SharedKeys.v00678, maskMove37)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, maskMove38), (EN.Certificate.SharedKeys.v00273, maskMove39), (EN.Certificate.SharedKeys.v00525, maskMove40), (EN.Certificate.SharedKeys.v00585, maskMove35), (EN.Certificate.SharedKeys.v00678, maskMove37)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-135169) 8388608, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00460, maskMove39), (EN.Certificate.SharedKeys.v00986, maskMove41), (EN.Certificate.SharedKeys.v01658, maskMove42), (EN.Certificate.SharedKeys.v01658, maskMove43), (EN.Certificate.SharedKeys.v02389, maskMove44), (EN.Certificate.SharedKeys.v02496, maskMove45), (EN.Certificate.SharedKeys.v03058, maskMove46), (EN.Certificate.SharedKeys.v03058, maskMove47), (EN.Certificate.SharedKeys.v03509, maskMove48)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (457529) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00451, maskMove49), (EN.Certificate.SharedKeys.v01165, maskMove50), (EN.Certificate.SharedKeys.v01658, maskMove42), (EN.Certificate.SharedKeys.v02203, maskMove51), (EN.Certificate.SharedKeys.v02389, maskMove44), (EN.Certificate.SharedKeys.v02723, maskMove52), (EN.Certificate.SharedKeys.v03058, maskMove46), (EN.Certificate.SharedKeys.v03263, maskMove53), (EN.Certificate.SharedKeys.v03509, maskMove48)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (457529) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2205109) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00448, maskMove39), (EN.Certificate.SharedKeys.v02023, maskMove54), (EN.Certificate.SharedKeys.v02496, maskMove45), (EN.Certificate.SharedKeys.v02723, maskMove52), (EN.Certificate.SharedKeys.v03058, maskMove46), (EN.Certificate.SharedKeys.v02723, maskMove55), (EN.Certificate.SharedKeys.v03058, maskMove47), (EN.Certificate.SharedKeys.v03263, maskMove53), (EN.Certificate.SharedKeys.v03509, maskMove48)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-56857) 8388608, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02014, maskMove56), (EN.Certificate.SharedKeys.v06068, maskMove57), (EN.Certificate.SharedKeys.v12329, maskMove58), (EN.Certificate.SharedKeys.v07295, maskMove59), (EN.Certificate.SharedKeys.v12409, maskMove60), (EN.Certificate.SharedKeys.v09578, maskMove61), (EN.Certificate.SharedKeys.v12568, maskMove62), (EN.Certificate.SharedKeys.v10013, maskMove63), (EN.Certificate.SharedKeys.v12737, maskMove64), (EN.Certificate.SharedKeys.v09578, maskMove65), (EN.Certificate.SharedKeys.v12568, maskMove66), (EN.Certificate.SharedKeys.v10013, maskMove67), (EN.Certificate.SharedKeys.v12737, maskMove68), (EN.Certificate.SharedKeys.v12827, maskMove69), (EN.Certificate.SharedKeys.v13025, maskMove70), (EN.Certificate.SharedKeys.v13136, maskMove71), (EN.Certificate.SharedKeys.v13384, maskMove72)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (126767) 33554432, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02020, maskMove56), (EN.Certificate.SharedKeys.v04848, maskMove73), (EN.Certificate.SharedKeys.v06202, maskMove74), (EN.Certificate.SharedKeys.v07192, maskMove75), (EN.Certificate.SharedKeys.v08902, maskMove76), (EN.Certificate.SharedKeys.v07192, maskMove77), (EN.Certificate.SharedKeys.v08902, maskMove78), (EN.Certificate.SharedKeys.v12008, maskMove79), (EN.Certificate.SharedKeys.v12133, maskMove80), (EN.Certificate.SharedKeys.v07295, maskMove59), (EN.Certificate.SharedKeys.v12409, maskMove60), (EN.Certificate.SharedKeys.v10013, maskMove63), (EN.Certificate.SharedKeys.v12737, maskMove64), (EN.Certificate.SharedKeys.v10013, maskMove67), (EN.Certificate.SharedKeys.v12737, maskMove68), (EN.Certificate.SharedKeys.v13136, maskMove71), (EN.Certificate.SharedKeys.v13384, maskMove72)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-16863) 4194304, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02016, maskMove81), (EN.Certificate.SharedKeys.v05110, maskMove82), (EN.Certificate.SharedKeys.v06362, maskMove83), (EN.Certificate.SharedKeys.v07192, maskMove75), (EN.Certificate.SharedKeys.v08902, maskMove76), (EN.Certificate.SharedKeys.v08597, maskMove84), (EN.Certificate.SharedKeys.v09143, maskMove85), (EN.Certificate.SharedKeys.v12008, maskMove79), (EN.Certificate.SharedKeys.v12133, maskMove80), (EN.Certificate.SharedKeys.v09578, maskMove61), (EN.Certificate.SharedKeys.v12568, maskMove62), (EN.Certificate.SharedKeys.v10013, maskMove63), (EN.Certificate.SharedKeys.v12737, maskMove64), (EN.Certificate.SharedKeys.v12827, maskMove69), (EN.Certificate.SharedKeys.v13025, maskMove70), (EN.Certificate.SharedKeys.v13136, maskMove71), (EN.Certificate.SharedKeys.v13384, maskMove72)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-16863) 4194304, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-312853) 16777216, #[(⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 7, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02024, maskMove56), (EN.Certificate.SharedKeys.v04556, maskMove86), (EN.Certificate.SharedKeys.v06202, maskMove74), (EN.Certificate.SharedKeys.v06362, maskMove83), (EN.Certificate.SharedKeys.v08902, maskMove76), (EN.Certificate.SharedKeys.v06362, maskMove87), (EN.Certificate.SharedKeys.v08902, maskMove78), (EN.Certificate.SharedKeys.v09143, maskMove85), (EN.Certificate.SharedKeys.v12133, maskMove80), (EN.Certificate.SharedKeys.v12329, maskMove58), (EN.Certificate.SharedKeys.v12409, maskMove60), (EN.Certificate.SharedKeys.v12568, maskMove62), (EN.Certificate.SharedKeys.v12737, maskMove64), (EN.Certificate.SharedKeys.v12568, maskMove66), (EN.Certificate.SharedKeys.v12737, maskMove68), (EN.Certificate.SharedKeys.v13025, maskMove70), (EN.Certificate.SharedKeys.v13384, maskMove72)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-656525) 67108864, #[(⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06068, maskMove0), (EN.Certificate.SharedKeys.v16526, maskMove88), (EN.Certificate.SharedKeys.v17295, maskMove89), (EN.Certificate.SharedKeys.v18627, maskMove90), (EN.Certificate.SharedKeys.v19549, maskMove91), (EN.Certificate.SharedKeys.v18627, maskMove92), (EN.Certificate.SharedKeys.v19549, maskMove93), (EN.Certificate.SharedKeys.v22912, maskMove94), (EN.Certificate.SharedKeys.v23279, maskMove95), (EN.Certificate.SharedKeys.v22078, maskMove96), (EN.Certificate.SharedKeys.v24290, maskMove97), (EN.Certificate.SharedKeys.v25861, maskMove98), (EN.Certificate.SharedKeys.v26770, maskMove99), (EN.Certificate.SharedKeys.v25861, maskMove100), (EN.Certificate.SharedKeys.v26770, maskMove101), (EN.Certificate.SharedKeys.v30455, maskMove102), (EN.Certificate.SharedKeys.v30938, maskMove103), (EN.Certificate.SharedKeys.v25136, maskMove2), (EN.Certificate.SharedKeys.v25189, maskMove4), (EN.Certificate.SharedKeys.v28279, maskMove6), (EN.Certificate.SharedKeys.v28364, maskMove8), (EN.Certificate.SharedKeys.v28279, maskMove10), (EN.Certificate.SharedKeys.v28364, maskMove12), (EN.Certificate.SharedKeys.v31348, maskMove14), (EN.Certificate.SharedKeys.v31697, maskMove16), (EN.Certificate.SharedKeys.v32056, maskMove18), (EN.Certificate.SharedKeys.v32127, maskMove20), (EN.Certificate.SharedKeys.v32209, maskMove22), (EN.Certificate.SharedKeys.v32330, maskMove24), (EN.Certificate.SharedKeys.v32209, maskMove26), (EN.Certificate.SharedKeys.v32330, maskMove28), (EN.Certificate.SharedKeys.v32417, maskMove30), (EN.Certificate.SharedKeys.v32523, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (53085) 33554432, #[(⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06067, maskMove0), (EN.Certificate.SharedKeys.v16743, maskMove104), (EN.Certificate.SharedKeys.v17295, maskMove89), (EN.Certificate.SharedKeys.v19402, maskMove105), (EN.Certificate.SharedKeys.v19549, maskMove91), (EN.Certificate.SharedKeys.v19402, maskMove106), (EN.Certificate.SharedKeys.v19549, maskMove93), (EN.Certificate.SharedKeys.v23215, maskMove107), (EN.Certificate.SharedKeys.v23279, maskMove95), (EN.Certificate.SharedKeys.v24174, maskMove108), (EN.Certificate.SharedKeys.v24290, maskMove97), (EN.Certificate.SharedKeys.v26539, maskMove109), (EN.Certificate.SharedKeys.v26770, maskMove99), (EN.Certificate.SharedKeys.v26539, maskMove110), (EN.Certificate.SharedKeys.v26770, maskMove101), (EN.Certificate.SharedKeys.v30890, maskMove111), (EN.Certificate.SharedKeys.v30938, maskMove103), (EN.Certificate.SharedKeys.v24561, maskMove112), (EN.Certificate.SharedKeys.v25189, maskMove4), (EN.Certificate.SharedKeys.v27552, maskMove7), (EN.Certificate.SharedKeys.v28364, maskMove8), (EN.Certificate.SharedKeys.v27552, maskMove11), (EN.Certificate.SharedKeys.v28364, maskMove12), (EN.Certificate.SharedKeys.v31649, maskMove15), (EN.Certificate.SharedKeys.v31697, maskMove16), (EN.Certificate.SharedKeys.v32081, maskMove113), (EN.Certificate.SharedKeys.v32127, maskMove20), (EN.Certificate.SharedKeys.v32264, maskMove23), (EN.Certificate.SharedKeys.v32330, maskMove24), (EN.Certificate.SharedKeys.v32264, maskMove27), (EN.Certificate.SharedKeys.v32330, maskMove28), (EN.Certificate.SharedKeys.v32465, maskMove31), (EN.Certificate.SharedKeys.v32523, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-322661) 67108864, #[(⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06066, maskMove114), (EN.Certificate.SharedKeys.v17998, maskMove115), (EN.Certificate.SharedKeys.v18627, maskMove90), (EN.Certificate.SharedKeys.v19402, maskMove105), (EN.Certificate.SharedKeys.v19549, maskMove91), (EN.Certificate.SharedKeys.v22674, maskMove116), (EN.Certificate.SharedKeys.v22912, maskMove94), (EN.Certificate.SharedKeys.v23215, maskMove107), (EN.Certificate.SharedKeys.v23279, maskMove95), (EN.Certificate.SharedKeys.v24683, maskMove117), (EN.Certificate.SharedKeys.v25861, maskMove98), (EN.Certificate.SharedKeys.v26539, maskMove109), (EN.Certificate.SharedKeys.v26770, maskMove99), (EN.Certificate.SharedKeys.v30416, maskMove118), (EN.Certificate.SharedKeys.v30455, maskMove102), (EN.Certificate.SharedKeys.v30890, maskMove111), (EN.Certificate.SharedKeys.v30938, maskMove103), (EN.Certificate.SharedKeys.v27410, maskMove119), (EN.Certificate.SharedKeys.v28279, maskMove6), (EN.Certificate.SharedKeys.v27552, maskMove7), (EN.Certificate.SharedKeys.v28364, maskMove8), (EN.Certificate.SharedKeys.v31309, maskMove13), (EN.Certificate.SharedKeys.v31348, maskMove14), (EN.Certificate.SharedKeys.v31649, maskMove15), (EN.Certificate.SharedKeys.v31697, maskMove16), (EN.Certificate.SharedKeys.v32153, maskMove21), (EN.Certificate.SharedKeys.v32209, maskMove22), (EN.Certificate.SharedKeys.v32264, maskMove23), (EN.Certificate.SharedKeys.v32330, maskMove24), (EN.Certificate.SharedKeys.v32369, maskMove29), (EN.Certificate.SharedKeys.v32417, maskMove30), (EN.Certificate.SharedKeys.v32465, maskMove31), (EN.Certificate.SharedKeys.v32523, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove152 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-322661) 67108864, #[(⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06066, maskMove0), (EN.Certificate.SharedKeys.v17998, maskMove1), (EN.Certificate.SharedKeys.v18627, maskMove2), (EN.Certificate.SharedKeys.v19402, maskMove3), (EN.Certificate.SharedKeys.v19549, maskMove4), (EN.Certificate.SharedKeys.v22674, maskMove5), (EN.Certificate.SharedKeys.v22912, maskMove6), (EN.Certificate.SharedKeys.v23215, maskMove7), (EN.Certificate.SharedKeys.v23279, maskMove8), (EN.Certificate.SharedKeys.v24683, maskMove9), (EN.Certificate.SharedKeys.v25861, maskMove10), (EN.Certificate.SharedKeys.v26539, maskMove11), (EN.Certificate.SharedKeys.v26770, maskMove12), (EN.Certificate.SharedKeys.v30416, maskMove13), (EN.Certificate.SharedKeys.v30455, maskMove14), (EN.Certificate.SharedKeys.v30890, maskMove15), (EN.Certificate.SharedKeys.v30938, maskMove16), (EN.Certificate.SharedKeys.v27410, maskMove17), (EN.Certificate.SharedKeys.v28279, maskMove18), (EN.Certificate.SharedKeys.v27552, maskMove19), (EN.Certificate.SharedKeys.v28364, maskMove20), (EN.Certificate.SharedKeys.v31309, maskMove21), (EN.Certificate.SharedKeys.v31348, maskMove22), (EN.Certificate.SharedKeys.v31649, maskMove23), (EN.Certificate.SharedKeys.v31697, maskMove24), (EN.Certificate.SharedKeys.v32153, maskMove25), (EN.Certificate.SharedKeys.v32209, maskMove26), (EN.Certificate.SharedKeys.v32264, maskMove27), (EN.Certificate.SharedKeys.v32330, maskMove28), (EN.Certificate.SharedKeys.v32369, maskMove29), (EN.Certificate.SharedKeys.v32417, maskMove30), (EN.Certificate.SharedKeys.v32465, maskMove31), (EN.Certificate.SharedKeys.v32523, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-632541) 33554432, #[(⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06065, maskMove33), (EN.Certificate.SharedKeys.v21642, maskMove34), (EN.Certificate.SharedKeys.v22078, maskMove35), (EN.Certificate.SharedKeys.v24174, maskMove36), (EN.Certificate.SharedKeys.v24290, maskMove37), (EN.Certificate.SharedKeys.v24683, maskMove9), (EN.Certificate.SharedKeys.v25861, maskMove10), (EN.Certificate.SharedKeys.v26539, maskMove11), (EN.Certificate.SharedKeys.v26770, maskMove12), (EN.Certificate.SharedKeys.v24683, maskMove38), (EN.Certificate.SharedKeys.v25861, maskMove39), (EN.Certificate.SharedKeys.v26539, maskMove40), (EN.Certificate.SharedKeys.v26770, maskMove41), (EN.Certificate.SharedKeys.v30416, maskMove13), (EN.Certificate.SharedKeys.v30455, maskMove14), (EN.Certificate.SharedKeys.v30890, maskMove15), (EN.Certificate.SharedKeys.v30938, maskMove16), (EN.Certificate.SharedKeys.v23500, maskMove42), (EN.Certificate.SharedKeys.v32056, maskMove43), (EN.Certificate.SharedKeys.v32081, maskMove44), (EN.Certificate.SharedKeys.v32127, maskMove45), (EN.Certificate.SharedKeys.v32153, maskMove25), (EN.Certificate.SharedKeys.v32209, maskMove26), (EN.Certificate.SharedKeys.v32264, maskMove27), (EN.Certificate.SharedKeys.v32330, maskMove28), (EN.Certificate.SharedKeys.v32153, maskMove46), (EN.Certificate.SharedKeys.v32209, maskMove47), (EN.Certificate.SharedKeys.v32264, maskMove48), (EN.Certificate.SharedKeys.v32330, maskMove49), (EN.Certificate.SharedKeys.v32369, maskMove29), (EN.Certificate.SharedKeys.v32417, maskMove30), (EN.Certificate.SharedKeys.v32465, maskMove31), (EN.Certificate.SharedKeys.v32523, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-20737) 67108864, #[(⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06064, maskMove33), (EN.Certificate.SharedKeys.v22049, maskMove50), (EN.Certificate.SharedKeys.v25136, maskMove51), (EN.Certificate.SharedKeys.v24561, maskMove52), (EN.Certificate.SharedKeys.v25189, maskMove53), (EN.Certificate.SharedKeys.v27410, maskMove17), (EN.Certificate.SharedKeys.v28279, maskMove18), (EN.Certificate.SharedKeys.v27552, maskMove19), (EN.Certificate.SharedKeys.v28364, maskMove20), (EN.Certificate.SharedKeys.v27410, maskMove54), (EN.Certificate.SharedKeys.v28279, maskMove55), (EN.Certificate.SharedKeys.v27552, maskMove56), (EN.Certificate.SharedKeys.v28364, maskMove57), (EN.Certificate.SharedKeys.v31309, maskMove21), (EN.Certificate.SharedKeys.v31348, maskMove22), (EN.Certificate.SharedKeys.v31649, maskMove23), (EN.Certificate.SharedKeys.v31697, maskMove24), (EN.Certificate.SharedKeys.v23500, maskMove42), (EN.Certificate.SharedKeys.v32056, maskMove43), (EN.Certificate.SharedKeys.v32081, maskMove44), (EN.Certificate.SharedKeys.v32127, maskMove45), (EN.Certificate.SharedKeys.v32153, maskMove25), (EN.Certificate.SharedKeys.v32209, maskMove26), (EN.Certificate.SharedKeys.v32264, maskMove27), (EN.Certificate.SharedKeys.v32330, maskMove28), (EN.Certificate.SharedKeys.v32153, maskMove46), (EN.Certificate.SharedKeys.v32209, maskMove47), (EN.Certificate.SharedKeys.v32264, maskMove48), (EN.Certificate.SharedKeys.v32330, maskMove49), (EN.Certificate.SharedKeys.v32369, maskMove29), (EN.Certificate.SharedKeys.v32417, maskMove30), (EN.Certificate.SharedKeys.v32465, maskMove31), (EN.Certificate.SharedKeys.v32523, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-849389) 33554432, #[(⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02430, maskMove58), (EN.Certificate.SharedKeys.v06074, maskMove59), (EN.Certificate.SharedKeys.v07300, maskMove60), (EN.Certificate.SharedKeys.v09617, maskMove61), (EN.Certificate.SharedKeys.v10056, maskMove62), (EN.Certificate.SharedKeys.v09617, maskMove63), (EN.Certificate.SharedKeys.v10056, maskMove64), (EN.Certificate.SharedKeys.v12834, maskMove65), (EN.Certificate.SharedKeys.v13143, maskMove66), (EN.Certificate.SharedKeys.v12376, maskMove67), (EN.Certificate.SharedKeys.v12474, maskMove68), (EN.Certificate.SharedKeys.v12877, maskMove69), (EN.Certificate.SharedKeys.v13236, maskMove70), (EN.Certificate.SharedKeys.v12877, maskMove71), (EN.Certificate.SharedKeys.v13236, maskMove72), (EN.Certificate.SharedKeys.v14494, maskMove73), (EN.Certificate.SharedKeys.v14555, maskMove74)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-33223) 33554432, #[(⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02434, maskMove58), (EN.Certificate.SharedKeys.v04856, maskMove75), (EN.Certificate.SharedKeys.v07300, maskMove60), (EN.Certificate.SharedKeys.v07328, maskMove76), (EN.Certificate.SharedKeys.v10056, maskMove62), (EN.Certificate.SharedKeys.v07328, maskMove77), (EN.Certificate.SharedKeys.v10056, maskMove64), (EN.Certificate.SharedKeys.v12448, maskMove78), (EN.Certificate.SharedKeys.v13143, maskMove66), (EN.Certificate.SharedKeys.v07358, maskMove79), (EN.Certificate.SharedKeys.v12474, maskMove68), (EN.Certificate.SharedKeys.v10140, maskMove80), (EN.Certificate.SharedKeys.v13236, maskMove70), (EN.Certificate.SharedKeys.v10140, maskMove81), (EN.Certificate.SharedKeys.v13236, maskMove72), (EN.Certificate.SharedKeys.v13289, maskMove82), (EN.Certificate.SharedKeys.v14555, maskMove74)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-22405) 33554432, #[(⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02429, maskMove83), (EN.Certificate.SharedKeys.v06166, maskMove84), (EN.Certificate.SharedKeys.v07328, maskMove76), (EN.Certificate.SharedKeys.v09617, maskMove61), (EN.Certificate.SharedKeys.v10056, maskMove62), (EN.Certificate.SharedKeys.v12339, maskMove85), (EN.Certificate.SharedKeys.v12448, maskMove78), (EN.Certificate.SharedKeys.v12834, maskMove65), (EN.Certificate.SharedKeys.v13143, maskMove66), (EN.Certificate.SharedKeys.v09668, maskMove86), (EN.Certificate.SharedKeys.v10140, maskMove80), (EN.Certificate.SharedKeys.v12877, maskMove69), (EN.Certificate.SharedKeys.v13236, maskMove70), (EN.Certificate.SharedKeys.v12930, maskMove87), (EN.Certificate.SharedKeys.v13289, maskMove82), (EN.Certificate.SharedKeys.v14494, maskMove73), (EN.Certificate.SharedKeys.v14555, maskMove74)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-22405) 33554432, #[(⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-118093) 16777216, #[(⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02428, maskMove58), (EN.Certificate.SharedKeys.v06191, maskMove88), (EN.Certificate.SharedKeys.v07358, maskMove79), (EN.Certificate.SharedKeys.v12376, maskMove67), (EN.Certificate.SharedKeys.v12474, maskMove68), (EN.Certificate.SharedKeys.v09668, maskMove86), (EN.Certificate.SharedKeys.v10140, maskMove80), (EN.Certificate.SharedKeys.v12877, maskMove69), (EN.Certificate.SharedKeys.v13236, maskMove70), (EN.Certificate.SharedKeys.v09668, maskMove89), (EN.Certificate.SharedKeys.v10140, maskMove81), (EN.Certificate.SharedKeys.v12877, maskMove71), (EN.Certificate.SharedKeys.v13236, maskMove72), (EN.Certificate.SharedKeys.v12930, maskMove87), (EN.Certificate.SharedKeys.v13289, maskMove82), (EN.Certificate.SharedKeys.v14494, maskMove73), (EN.Certificate.SharedKeys.v14555, maskMove74)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-536213) 16777216, #[(⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06074, maskMove90), (EN.Certificate.SharedKeys.v16527, maskMove91), (EN.Certificate.SharedKeys.v17296, maskMove92), (EN.Certificate.SharedKeys.v18633, maskMove93), (EN.Certificate.SharedKeys.v19550, maskMove94), (EN.Certificate.SharedKeys.v18633, maskMove95), (EN.Certificate.SharedKeys.v19550, maskMove96), (EN.Certificate.SharedKeys.v22916, maskMove97), (EN.Certificate.SharedKeys.v23280, maskMove98), (EN.Certificate.SharedKeys.v22116, maskMove99), (EN.Certificate.SharedKeys.v24293, maskMove100), (EN.Certificate.SharedKeys.v25865, maskMove101), (EN.Certificate.SharedKeys.v26773, maskMove102), (EN.Certificate.SharedKeys.v25865, maskMove103), (EN.Certificate.SharedKeys.v26773, maskMove104), (EN.Certificate.SharedKeys.v30456, maskMove105), (EN.Certificate.SharedKeys.v30939, maskMove106), (EN.Certificate.SharedKeys.v25138, maskMove107), (EN.Certificate.SharedKeys.v25192, maskMove108), (EN.Certificate.SharedKeys.v28281, maskMove109), (EN.Certificate.SharedKeys.v28367, maskMove110), (EN.Certificate.SharedKeys.v28281, maskMove111), (EN.Certificate.SharedKeys.v28367, maskMove112), (EN.Certificate.SharedKeys.v31349, maskMove113), (EN.Certificate.SharedKeys.v31698, maskMove114), (EN.Certificate.SharedKeys.v32091, maskMove115), (EN.Certificate.SharedKeys.v32559, maskMove116), (EN.Certificate.SharedKeys.v32680, maskMove117), (EN.Certificate.SharedKeys.v32824, maskMove118), (EN.Certificate.SharedKeys.v32680, maskMove119), (EN.Certificate.SharedKeys.v32824, maskMove120), (EN.Certificate.SharedKeys.v32936, maskMove121), (EN.Certificate.SharedKeys.v33063, maskMove122)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (509281) 67108864, #[(⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06073, maskMove90), (EN.Certificate.SharedKeys.v16744, maskMove123), (EN.Certificate.SharedKeys.v17296, maskMove92), (EN.Certificate.SharedKeys.v19404, maskMove124), (EN.Certificate.SharedKeys.v19550, maskMove94), (EN.Certificate.SharedKeys.v19404, maskMove125), (EN.Certificate.SharedKeys.v19550, maskMove96), (EN.Certificate.SharedKeys.v23217, maskMove126), (EN.Certificate.SharedKeys.v23280, maskMove98), (EN.Certificate.SharedKeys.v24175, maskMove127), (EN.Certificate.SharedKeys.v24293, maskMove100), (EN.Certificate.SharedKeys.v26542, maskMove128), (EN.Certificate.SharedKeys.v26773, maskMove102), (EN.Certificate.SharedKeys.v26542, maskMove129), (EN.Certificate.SharedKeys.v26773, maskMove104), (EN.Certificate.SharedKeys.v30891, maskMove130), (EN.Certificate.SharedKeys.v30939, maskMove106), (EN.Certificate.SharedKeys.v24562, maskMove131), (EN.Certificate.SharedKeys.v25192, maskMove108), (EN.Certificate.SharedKeys.v27555, maskMove132), (EN.Certificate.SharedKeys.v28367, maskMove110), (EN.Certificate.SharedKeys.v27555, maskMove133), (EN.Certificate.SharedKeys.v28367, maskMove112), (EN.Certificate.SharedKeys.v31650, maskMove134), (EN.Certificate.SharedKeys.v31698, maskMove114), (EN.Certificate.SharedKeys.v32524, maskMove135), (EN.Certificate.SharedKeys.v32559, maskMove116), (EN.Certificate.SharedKeys.v32746, maskMove136), (EN.Certificate.SharedKeys.v32824, maskMove118), (EN.Certificate.SharedKeys.v32746, maskMove137), (EN.Certificate.SharedKeys.v32824, maskMove120), (EN.Certificate.SharedKeys.v32994, maskMove138), (EN.Certificate.SharedKeys.v33063, maskMove122)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (12787) 67108864, #[(⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06072, maskMove139), (EN.Certificate.SharedKeys.v18386, maskMove140), (EN.Certificate.SharedKeys.v18633, maskMove93), (EN.Certificate.SharedKeys.v19404, maskMove124), (EN.Certificate.SharedKeys.v19550, maskMove94), (EN.Certificate.SharedKeys.v22678, maskMove141), (EN.Certificate.SharedKeys.v22916, maskMove97), (EN.Certificate.SharedKeys.v23217, maskMove126), (EN.Certificate.SharedKeys.v23280, maskMove98), (EN.Certificate.SharedKeys.v25738, maskMove142), (EN.Certificate.SharedKeys.v25865, maskMove101), (EN.Certificate.SharedKeys.v26542, maskMove128), (EN.Certificate.SharedKeys.v26773, maskMove102), (EN.Certificate.SharedKeys.v30417, maskMove143), (EN.Certificate.SharedKeys.v30456, maskMove105), (EN.Certificate.SharedKeys.v30891, maskMove130), (EN.Certificate.SharedKeys.v30939, maskMove106), (EN.Certificate.SharedKeys.v27419, maskMove144), (EN.Certificate.SharedKeys.v28281, maskMove109), (EN.Certificate.SharedKeys.v27555, maskMove132), (EN.Certificate.SharedKeys.v28367, maskMove110), (EN.Certificate.SharedKeys.v31310, maskMove145), (EN.Certificate.SharedKeys.v31349, maskMove113), (EN.Certificate.SharedKeys.v31650, maskMove134), (EN.Certificate.SharedKeys.v31698, maskMove114), (EN.Certificate.SharedKeys.v32614, maskMove146), (EN.Certificate.SharedKeys.v32680, maskMove117), (EN.Certificate.SharedKeys.v32746, maskMove136), (EN.Certificate.SharedKeys.v32824, maskMove118), (EN.Certificate.SharedKeys.v32878, maskMove147), (EN.Certificate.SharedKeys.v32936, maskMove121), (EN.Certificate.SharedKeys.v32994, maskMove138), (EN.Certificate.SharedKeys.v33063, maskMove122)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (12787) 67108864, #[(⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-237893) 16777216, #[(⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06071, maskMove90), (EN.Certificate.SharedKeys.v21771, maskMove148), (EN.Certificate.SharedKeys.v22116, maskMove99), (EN.Certificate.SharedKeys.v24175, maskMove127), (EN.Certificate.SharedKeys.v24293, maskMove100), (EN.Certificate.SharedKeys.v25738, maskMove142), (EN.Certificate.SharedKeys.v25865, maskMove101), (EN.Certificate.SharedKeys.v26542, maskMove128), (EN.Certificate.SharedKeys.v26773, maskMove102), (EN.Certificate.SharedKeys.v25738, maskMove149), (EN.Certificate.SharedKeys.v25865, maskMove103), (EN.Certificate.SharedKeys.v26542, maskMove129), (EN.Certificate.SharedKeys.v26773, maskMove104), (EN.Certificate.SharedKeys.v30417, maskMove143), (EN.Certificate.SharedKeys.v30456, maskMove105), (EN.Certificate.SharedKeys.v30891, maskMove130), (EN.Certificate.SharedKeys.v30939, maskMove106), (EN.Certificate.SharedKeys.v32057, maskMove150), (EN.Certificate.SharedKeys.v32091, maskMove115), (EN.Certificate.SharedKeys.v32524, maskMove135), (EN.Certificate.SharedKeys.v32559, maskMove116), (EN.Certificate.SharedKeys.v32614, maskMove146), (EN.Certificate.SharedKeys.v32680, maskMove117), (EN.Certificate.SharedKeys.v32746, maskMove136), (EN.Certificate.SharedKeys.v32824, maskMove118), (EN.Certificate.SharedKeys.v32614, maskMove151), (EN.Certificate.SharedKeys.v32680, maskMove119), (EN.Certificate.SharedKeys.v32746, maskMove137), (EN.Certificate.SharedKeys.v32824, maskMove120), (EN.Certificate.SharedKeys.v32878, maskMove147), (EN.Certificate.SharedKeys.v32936, maskMove121), (EN.Certificate.SharedKeys.v32994, maskMove138), (EN.Certificate.SharedKeys.v33063, maskMove122)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (7143) 33554432, #[(⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06070, maskMove90), (EN.Certificate.SharedKeys.v24159, maskMove152), (EN.Certificate.SharedKeys.v25138, maskMove107), (EN.Certificate.SharedKeys.v24562, maskMove131), (EN.Certificate.SharedKeys.v25192, maskMove108), (EN.Certificate.SharedKeys.v27419, maskMove144), (EN.Certificate.SharedKeys.v28281, maskMove109), (EN.Certificate.SharedKeys.v27555, maskMove132), (EN.Certificate.SharedKeys.v28367, maskMove110), (EN.Certificate.SharedKeys.v27419, maskMove153), (EN.Certificate.SharedKeys.v28281, maskMove111), (EN.Certificate.SharedKeys.v27555, maskMove133), (EN.Certificate.SharedKeys.v28367, maskMove112), (EN.Certificate.SharedKeys.v31310, maskMove145), (EN.Certificate.SharedKeys.v31349, maskMove113), (EN.Certificate.SharedKeys.v31650, maskMove134), (EN.Certificate.SharedKeys.v31698, maskMove114), (EN.Certificate.SharedKeys.v32057, maskMove150), (EN.Certificate.SharedKeys.v32091, maskMove115), (EN.Certificate.SharedKeys.v32524, maskMove135), (EN.Certificate.SharedKeys.v32559, maskMove116), (EN.Certificate.SharedKeys.v32614, maskMove146), (EN.Certificate.SharedKeys.v32680, maskMove117), (EN.Certificate.SharedKeys.v32746, maskMove136), (EN.Certificate.SharedKeys.v32824, maskMove118), (EN.Certificate.SharedKeys.v32614, maskMove151), (EN.Certificate.SharedKeys.v32680, maskMove119), (EN.Certificate.SharedKeys.v32746, maskMove137), (EN.Certificate.SharedKeys.v32824, maskMove120), (EN.Certificate.SharedKeys.v32878, maskMove147), (EN.Certificate.SharedKeys.v32936, maskMove121), (EN.Certificate.SharedKeys.v32994, maskMove138), (EN.Certificate.SharedKeys.v33063, maskMove122)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-42353) 8388608, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02471, maskMove58), (EN.Certificate.SharedKeys.v06080, maskMove59), (EN.Certificate.SharedKeys.v07318, maskMove60), (EN.Certificate.SharedKeys.v09650, maskMove61), (EN.Certificate.SharedKeys.v10096, maskMove62), (EN.Certificate.SharedKeys.v09650, maskMove63), (EN.Certificate.SharedKeys.v10096, maskMove64), (EN.Certificate.SharedKeys.v12859, maskMove65), (EN.Certificate.SharedKeys.v13174, maskMove66), (EN.Certificate.SharedKeys.v12393, maskMove67), (EN.Certificate.SharedKeys.v12490, maskMove68), (EN.Certificate.SharedKeys.v12925, maskMove69), (EN.Certificate.SharedKeys.v13284, maskMove70), (EN.Certificate.SharedKeys.v12925, maskMove71), (EN.Certificate.SharedKeys.v13284, maskMove72), (EN.Certificate.SharedKeys.v14523, maskMove73), (EN.Certificate.SharedKeys.v14584, maskMove74)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1040393) 67108864, #[(⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02475, maskMove58), (EN.Certificate.SharedKeys.v04878, maskMove75), (EN.Certificate.SharedKeys.v07318, maskMove60), (EN.Certificate.SharedKeys.v07353, maskMove76), (EN.Certificate.SharedKeys.v10096, maskMove62), (EN.Certificate.SharedKeys.v07353, maskMove77), (EN.Certificate.SharedKeys.v10096, maskMove64), (EN.Certificate.SharedKeys.v12463, maskMove78), (EN.Certificate.SharedKeys.v13174, maskMove66), (EN.Certificate.SharedKeys.v07369, maskMove79), (EN.Certificate.SharedKeys.v12490, maskMove68), (EN.Certificate.SharedKeys.v10173, maskMove80), (EN.Certificate.SharedKeys.v13284, maskMove70), (EN.Certificate.SharedKeys.v10173, maskMove81), (EN.Certificate.SharedKeys.v13284, maskMove72), (EN.Certificate.SharedKeys.v13301, maskMove82), (EN.Certificate.SharedKeys.v14584, maskMove74)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06832
end
