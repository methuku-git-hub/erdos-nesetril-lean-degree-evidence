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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06656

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
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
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
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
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
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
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
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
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
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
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
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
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
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 133592
  destination := 6826
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1144443) 33554432, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05978, maskMove0), (EN.Certificate.SharedKeys.v16739, maskMove1), (EN.Certificate.SharedKeys.v17279, maskMove2), (EN.Certificate.SharedKeys.v19381, maskMove3), (EN.Certificate.SharedKeys.v19515, maskMove4), (EN.Certificate.SharedKeys.v19381, maskMove5), (EN.Certificate.SharedKeys.v19515, maskMove6), (EN.Certificate.SharedKeys.v23200, maskMove7), (EN.Certificate.SharedKeys.v23250, maskMove8), (EN.Certificate.SharedKeys.v24147, maskMove9), (EN.Certificate.SharedKeys.v24270, maskMove10), (EN.Certificate.SharedKeys.v26498, maskMove11), (EN.Certificate.SharedKeys.v26729, maskMove12), (EN.Certificate.SharedKeys.v26498, maskMove13), (EN.Certificate.SharedKeys.v26729, maskMove14), (EN.Certificate.SharedKeys.v30866, maskMove15), (EN.Certificate.SharedKeys.v30901, maskMove16), (EN.Certificate.SharedKeys.v24556, maskMove17), (EN.Certificate.SharedKeys.v25183, maskMove18), (EN.Certificate.SharedKeys.v27541, maskMove19), (EN.Certificate.SharedKeys.v28353, maskMove20), (EN.Certificate.SharedKeys.v27541, maskMove21), (EN.Certificate.SharedKeys.v28353, maskMove22), (EN.Certificate.SharedKeys.v31628, maskMove23), (EN.Certificate.SharedKeys.v31660, maskMove24), (EN.Certificate.SharedKeys.v32072, maskMove25), (EN.Certificate.SharedKeys.v32113, maskMove26), (EN.Certificate.SharedKeys.v32245, maskMove27), (EN.Certificate.SharedKeys.v32311, maskMove28), (EN.Certificate.SharedKeys.v32245, maskMove29), (EN.Certificate.SharedKeys.v32311, maskMove30), (EN.Certificate.SharedKeys.v32451, maskMove31), (EN.Certificate.SharedKeys.v32509, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-175197) 67108864, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05977, maskMove33), (EN.Certificate.SharedKeys.v18010, maskMove34), (EN.Certificate.SharedKeys.v18614, maskMove35), (EN.Certificate.SharedKeys.v19381, maskMove3), (EN.Certificate.SharedKeys.v19515, maskMove4), (EN.Certificate.SharedKeys.v22655, maskMove36), (EN.Certificate.SharedKeys.v22893, maskMove37), (EN.Certificate.SharedKeys.v23200, maskMove7), (EN.Certificate.SharedKeys.v23250, maskMove8), (EN.Certificate.SharedKeys.v24699, maskMove38), (EN.Certificate.SharedKeys.v25840, maskMove39), (EN.Certificate.SharedKeys.v26498, maskMove11), (EN.Certificate.SharedKeys.v26729, maskMove12), (EN.Certificate.SharedKeys.v30398, maskMove40), (EN.Certificate.SharedKeys.v30426, maskMove41), (EN.Certificate.SharedKeys.v30866, maskMove15), (EN.Certificate.SharedKeys.v30901, maskMove16), (EN.Certificate.SharedKeys.v27416, maskMove42), (EN.Certificate.SharedKeys.v28266, maskMove43), (EN.Certificate.SharedKeys.v27541, maskMove19), (EN.Certificate.SharedKeys.v28353, maskMove20), (EN.Certificate.SharedKeys.v31293, maskMove44), (EN.Certificate.SharedKeys.v31319, maskMove45), (EN.Certificate.SharedKeys.v31628, maskMove23), (EN.Certificate.SharedKeys.v31660, maskMove24), (EN.Certificate.SharedKeys.v32144, maskMove46), (EN.Certificate.SharedKeys.v32190, maskMove47), (EN.Certificate.SharedKeys.v32245, maskMove27), (EN.Certificate.SharedKeys.v32311, maskMove28), (EN.Certificate.SharedKeys.v32355, maskMove48), (EN.Certificate.SharedKeys.v32403, maskMove49), (EN.Certificate.SharedKeys.v32451, maskMove31), (EN.Certificate.SharedKeys.v32509, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-175197) 67108864, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (252261) 16777216, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05976, maskMove0), (EN.Certificate.SharedKeys.v21624, maskMove50), (EN.Certificate.SharedKeys.v22052, maskMove51), (EN.Certificate.SharedKeys.v24147, maskMove9), (EN.Certificate.SharedKeys.v24270, maskMove10), (EN.Certificate.SharedKeys.v24699, maskMove38), (EN.Certificate.SharedKeys.v25840, maskMove39), (EN.Certificate.SharedKeys.v26498, maskMove11), (EN.Certificate.SharedKeys.v26729, maskMove12), (EN.Certificate.SharedKeys.v24699, maskMove52), (EN.Certificate.SharedKeys.v25840, maskMove53), (EN.Certificate.SharedKeys.v26498, maskMove13), (EN.Certificate.SharedKeys.v26729, maskMove14), (EN.Certificate.SharedKeys.v30398, maskMove40), (EN.Certificate.SharedKeys.v30426, maskMove41), (EN.Certificate.SharedKeys.v30866, maskMove15), (EN.Certificate.SharedKeys.v30901, maskMove16), (EN.Certificate.SharedKeys.v23489, maskMove54), (EN.Certificate.SharedKeys.v32039, maskMove55), (EN.Certificate.SharedKeys.v32072, maskMove25), (EN.Certificate.SharedKeys.v32113, maskMove26), (EN.Certificate.SharedKeys.v32144, maskMove46), (EN.Certificate.SharedKeys.v32190, maskMove47), (EN.Certificate.SharedKeys.v32245, maskMove27), (EN.Certificate.SharedKeys.v32311, maskMove28), (EN.Certificate.SharedKeys.v32144, maskMove56), (EN.Certificate.SharedKeys.v32190, maskMove57), (EN.Certificate.SharedKeys.v32245, maskMove29), (EN.Certificate.SharedKeys.v32311, maskMove30), (EN.Certificate.SharedKeys.v32355, maskMove48), (EN.Certificate.SharedKeys.v32403, maskMove49), (EN.Certificate.SharedKeys.v32451, maskMove31), (EN.Certificate.SharedKeys.v32509, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4323065) 67108864, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05975, maskMove0), (EN.Certificate.SharedKeys.v22031, maskMove58), (EN.Certificate.SharedKeys.v25127, maskMove59), (EN.Certificate.SharedKeys.v24556, maskMove17), (EN.Certificate.SharedKeys.v25183, maskMove18), (EN.Certificate.SharedKeys.v27416, maskMove42), (EN.Certificate.SharedKeys.v28266, maskMove43), (EN.Certificate.SharedKeys.v27541, maskMove19), (EN.Certificate.SharedKeys.v28353, maskMove20), (EN.Certificate.SharedKeys.v27416, maskMove60), (EN.Certificate.SharedKeys.v28266, maskMove61), (EN.Certificate.SharedKeys.v27541, maskMove21), (EN.Certificate.SharedKeys.v28353, maskMove22), (EN.Certificate.SharedKeys.v31293, maskMove44), (EN.Certificate.SharedKeys.v31319, maskMove45), (EN.Certificate.SharedKeys.v31628, maskMove23), (EN.Certificate.SharedKeys.v31660, maskMove24), (EN.Certificate.SharedKeys.v23489, maskMove54), (EN.Certificate.SharedKeys.v32039, maskMove55), (EN.Certificate.SharedKeys.v32072, maskMove25), (EN.Certificate.SharedKeys.v32113, maskMove26), (EN.Certificate.SharedKeys.v32144, maskMove46), (EN.Certificate.SharedKeys.v32190, maskMove47), (EN.Certificate.SharedKeys.v32245, maskMove27), (EN.Certificate.SharedKeys.v32311, maskMove28), (EN.Certificate.SharedKeys.v32144, maskMove56), (EN.Certificate.SharedKeys.v32190, maskMove57), (EN.Certificate.SharedKeys.v32245, maskMove29), (EN.Certificate.SharedKeys.v32311, maskMove30), (EN.Certificate.SharedKeys.v32355, maskMove48), (EN.Certificate.SharedKeys.v32403, maskMove49), (EN.Certificate.SharedKeys.v32451, maskMove31), (EN.Certificate.SharedKeys.v32509, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2207265) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01919, maskMove62), (EN.Certificate.SharedKeys.v05986, maskMove63), (EN.Certificate.SharedKeys.v12311, maskMove64), (EN.Certificate.SharedKeys.v07238, maskMove65), (EN.Certificate.SharedKeys.v12367, maskMove66), (EN.Certificate.SharedKeys.v09531, maskMove67), (EN.Certificate.SharedKeys.v12540, maskMove68), (EN.Certificate.SharedKeys.v09852, maskMove69), (EN.Certificate.SharedKeys.v12641, maskMove70), (EN.Certificate.SharedKeys.v09597, maskMove71), (EN.Certificate.SharedKeys.v12583, maskMove72), (EN.Certificate.SharedKeys.v09978, maskMove73), (EN.Certificate.SharedKeys.v12730, maskMove74), (EN.Certificate.SharedKeys.v12778, maskMove75), (EN.Certificate.SharedKeys.v12992, maskMove76), (EN.Certificate.SharedKeys.v13087, maskMove77), (EN.Certificate.SharedKeys.v13351, maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1207409) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01928, maskMove62), (EN.Certificate.SharedKeys.v04804, maskMove79), (EN.Certificate.SharedKeys.v06144, maskMove80), (EN.Certificate.SharedKeys.v07125, maskMove81), (EN.Certificate.SharedKeys.v08769, maskMove82), (EN.Certificate.SharedKeys.v07185, maskMove83), (EN.Certificate.SharedKeys.v08783, maskMove84), (EN.Certificate.SharedKeys.v11971, maskMove85), (EN.Certificate.SharedKeys.v12073, maskMove86), (EN.Certificate.SharedKeys.v07238, maskMove65), (EN.Certificate.SharedKeys.v12367, maskMove66), (EN.Certificate.SharedKeys.v09852, maskMove69), (EN.Certificate.SharedKeys.v12641, maskMove70), (EN.Certificate.SharedKeys.v09978, maskMove73), (EN.Certificate.SharedKeys.v12730, maskMove74), (EN.Certificate.SharedKeys.v13087, maskMove77), (EN.Certificate.SharedKeys.v13351, maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2790515) 67108864, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01924, maskMove62), (EN.Certificate.SharedKeys.v05096, maskMove87), (EN.Certificate.SharedKeys.v06306, maskMove88), (EN.Certificate.SharedKeys.v07125, maskMove81), (EN.Certificate.SharedKeys.v08769, maskMove82), (EN.Certificate.SharedKeys.v08583, maskMove89), (EN.Certificate.SharedKeys.v09136, maskMove90), (EN.Certificate.SharedKeys.v11971, maskMove85), (EN.Certificate.SharedKeys.v12073, maskMove86), (EN.Certificate.SharedKeys.v09531, maskMove67), (EN.Certificate.SharedKeys.v12540, maskMove68), (EN.Certificate.SharedKeys.v09852, maskMove69), (EN.Certificate.SharedKeys.v12641, maskMove70), (EN.Certificate.SharedKeys.v12778, maskMove75), (EN.Certificate.SharedKeys.v12992, maskMove76), (EN.Certificate.SharedKeys.v13087, maskMove77), (EN.Certificate.SharedKeys.v13351, maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3997651) 67108864, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01921, maskMove62), (EN.Certificate.SharedKeys.v05201, maskMove91), (EN.Certificate.SharedKeys.v06327, maskMove92), (EN.Certificate.SharedKeys.v07185, maskMove83), (EN.Certificate.SharedKeys.v08783, maskMove84), (EN.Certificate.SharedKeys.v08583, maskMove89), (EN.Certificate.SharedKeys.v09136, maskMove90), (EN.Certificate.SharedKeys.v11971, maskMove85), (EN.Certificate.SharedKeys.v12073, maskMove86), (EN.Certificate.SharedKeys.v09597, maskMove71), (EN.Certificate.SharedKeys.v12583, maskMove72), (EN.Certificate.SharedKeys.v09978, maskMove73), (EN.Certificate.SharedKeys.v12730, maskMove74), (EN.Certificate.SharedKeys.v12778, maskMove75), (EN.Certificate.SharedKeys.v12992, maskMove76), (EN.Certificate.SharedKeys.v13087, maskMove77), (EN.Certificate.SharedKeys.v13351, maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-7078917) 67108864, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01933, maskMove62), (EN.Certificate.SharedKeys.v04527, maskMove93), (EN.Certificate.SharedKeys.v06144, maskMove80), (EN.Certificate.SharedKeys.v06306, maskMove88), (EN.Certificate.SharedKeys.v08769, maskMove82), (EN.Certificate.SharedKeys.v06327, maskMove92), (EN.Certificate.SharedKeys.v08783, maskMove84), (EN.Certificate.SharedKeys.v09136, maskMove90), (EN.Certificate.SharedKeys.v12073, maskMove86), (EN.Certificate.SharedKeys.v12311, maskMove64), (EN.Certificate.SharedKeys.v12367, maskMove66), (EN.Certificate.SharedKeys.v12540, maskMove68), (EN.Certificate.SharedKeys.v12641, maskMove70), (EN.Certificate.SharedKeys.v12583, maskMove72), (EN.Certificate.SharedKeys.v12730, maskMove74), (EN.Certificate.SharedKeys.v12992, maskMove76), (EN.Certificate.SharedKeys.v13351, maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-884611) 67108864, #[(⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05986, maskMove0), (EN.Certificate.SharedKeys.v16512, maskMove94), (EN.Certificate.SharedKeys.v17280, maskMove2), (EN.Certificate.SharedKeys.v18615, maskMove35), (EN.Certificate.SharedKeys.v19516, maskMove4), (EN.Certificate.SharedKeys.v18618, maskMove95), (EN.Certificate.SharedKeys.v19518, maskMove6), (EN.Certificate.SharedKeys.v22894, maskMove37), (EN.Certificate.SharedKeys.v23252, maskMove8), (EN.Certificate.SharedKeys.v22055, maskMove51), (EN.Certificate.SharedKeys.v24271, maskMove10), (EN.Certificate.SharedKeys.v25841, maskMove39), (EN.Certificate.SharedKeys.v26730, maskMove12), (EN.Certificate.SharedKeys.v25845, maskMove53), (EN.Certificate.SharedKeys.v26733, maskMove14), (EN.Certificate.SharedKeys.v30429, maskMove41), (EN.Certificate.SharedKeys.v30905, maskMove16), (EN.Certificate.SharedKeys.v25129, maskMove96), (EN.Certificate.SharedKeys.v25161, maskMove18), (EN.Certificate.SharedKeys.v28261, maskMove97), (EN.Certificate.SharedKeys.v28318, maskMove20), (EN.Certificate.SharedKeys.v28268, maskMove98), (EN.Certificate.SharedKeys.v28335, maskMove22), (EN.Certificate.SharedKeys.v31322, maskMove45), (EN.Certificate.SharedKeys.v31664, maskMove24), (EN.Certificate.SharedKeys.v32042, maskMove55), (EN.Certificate.SharedKeys.v32114, maskMove26), (EN.Certificate.SharedKeys.v32191, maskMove47), (EN.Certificate.SharedKeys.v32312, maskMove28), (EN.Certificate.SharedKeys.v32192, maskMove57), (EN.Certificate.SharedKeys.v32313, maskMove30), (EN.Certificate.SharedKeys.v32404, maskMove49), (EN.Certificate.SharedKeys.v32510, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-91777) 4194304, #[(⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05985, maskMove0), (EN.Certificate.SharedKeys.v16726, maskMove1), (EN.Certificate.SharedKeys.v17280, maskMove2), (EN.Certificate.SharedKeys.v19382, maskMove3), (EN.Certificate.SharedKeys.v19516, maskMove4), (EN.Certificate.SharedKeys.v19383, maskMove5), (EN.Certificate.SharedKeys.v19518, maskMove6), (EN.Certificate.SharedKeys.v23201, maskMove7), (EN.Certificate.SharedKeys.v23252, maskMove8), (EN.Certificate.SharedKeys.v24149, maskMove9), (EN.Certificate.SharedKeys.v24271, maskMove10), (EN.Certificate.SharedKeys.v26499, maskMove11), (EN.Certificate.SharedKeys.v26730, maskMove12), (EN.Certificate.SharedKeys.v26502, maskMove13), (EN.Certificate.SharedKeys.v26733, maskMove14), (EN.Certificate.SharedKeys.v30868, maskMove15), (EN.Certificate.SharedKeys.v30905, maskMove16), (EN.Certificate.SharedKeys.v24547, maskMove17), (EN.Certificate.SharedKeys.v25161, maskMove18), (EN.Certificate.SharedKeys.v27515, maskMove19), (EN.Certificate.SharedKeys.v28318, maskMove20), (EN.Certificate.SharedKeys.v27530, maskMove21), (EN.Certificate.SharedKeys.v28335, maskMove22), (EN.Certificate.SharedKeys.v31632, maskMove99), (EN.Certificate.SharedKeys.v31664, maskMove24), (EN.Certificate.SharedKeys.v32073, maskMove25), (EN.Certificate.SharedKeys.v32114, maskMove26), (EN.Certificate.SharedKeys.v32246, maskMove27), (EN.Certificate.SharedKeys.v32312, maskMove28), (EN.Certificate.SharedKeys.v32247, maskMove29), (EN.Certificate.SharedKeys.v32313, maskMove30), (EN.Certificate.SharedKeys.v32452, maskMove31), (EN.Certificate.SharedKeys.v32510, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-168163) 8388608, #[(⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05984, maskMove0), (EN.Certificate.SharedKeys.v17994, maskMove34), (EN.Certificate.SharedKeys.v18615, maskMove35), (EN.Certificate.SharedKeys.v19382, maskMove3), (EN.Certificate.SharedKeys.v19516, maskMove4), (EN.Certificate.SharedKeys.v22656, maskMove36), (EN.Certificate.SharedKeys.v22894, maskMove37), (EN.Certificate.SharedKeys.v23201, maskMove7), (EN.Certificate.SharedKeys.v23252, maskMove8), (EN.Certificate.SharedKeys.v24678, maskMove38), (EN.Certificate.SharedKeys.v25841, maskMove39), (EN.Certificate.SharedKeys.v26499, maskMove11), (EN.Certificate.SharedKeys.v26730, maskMove12), (EN.Certificate.SharedKeys.v30399, maskMove40), (EN.Certificate.SharedKeys.v30429, maskMove41), (EN.Certificate.SharedKeys.v30868, maskMove15), (EN.Certificate.SharedKeys.v30905, maskMove16), (EN.Certificate.SharedKeys.v27402, maskMove42), (EN.Certificate.SharedKeys.v28261, maskMove97), (EN.Certificate.SharedKeys.v27515, maskMove19), (EN.Certificate.SharedKeys.v28318, maskMove20), (EN.Certificate.SharedKeys.v31296, maskMove100), (EN.Certificate.SharedKeys.v31322, maskMove45), (EN.Certificate.SharedKeys.v31632, maskMove99), (EN.Certificate.SharedKeys.v31664, maskMove24), (EN.Certificate.SharedKeys.v32145, maskMove46), (EN.Certificate.SharedKeys.v32191, maskMove47), (EN.Certificate.SharedKeys.v32246, maskMove27), (EN.Certificate.SharedKeys.v32312, maskMove28), (EN.Certificate.SharedKeys.v32356, maskMove48), (EN.Certificate.SharedKeys.v32404, maskMove49), (EN.Certificate.SharedKeys.v32452, maskMove31), (EN.Certificate.SharedKeys.v32510, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1531189) 33554432, #[(⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05983, maskMove0), (EN.Certificate.SharedKeys.v18012, maskMove101), (EN.Certificate.SharedKeys.v18618, maskMove95), (EN.Certificate.SharedKeys.v19383, maskMove5), (EN.Certificate.SharedKeys.v19518, maskMove6), (EN.Certificate.SharedKeys.v22656, maskMove36), (EN.Certificate.SharedKeys.v22894, maskMove37), (EN.Certificate.SharedKeys.v23201, maskMove7), (EN.Certificate.SharedKeys.v23252, maskMove8), (EN.Certificate.SharedKeys.v24700, maskMove52), (EN.Certificate.SharedKeys.v25845, maskMove53), (EN.Certificate.SharedKeys.v26502, maskMove13), (EN.Certificate.SharedKeys.v26733, maskMove14), (EN.Certificate.SharedKeys.v30399, maskMove40), (EN.Certificate.SharedKeys.v30429, maskMove41), (EN.Certificate.SharedKeys.v30868, maskMove15), (EN.Certificate.SharedKeys.v30905, maskMove16), (EN.Certificate.SharedKeys.v27413, maskMove60), (EN.Certificate.SharedKeys.v28268, maskMove98), (EN.Certificate.SharedKeys.v27530, maskMove21), (EN.Certificate.SharedKeys.v28335, maskMove22), (EN.Certificate.SharedKeys.v31296, maskMove100), (EN.Certificate.SharedKeys.v31322, maskMove45), (EN.Certificate.SharedKeys.v31632, maskMove99), (EN.Certificate.SharedKeys.v31664, maskMove24), (EN.Certificate.SharedKeys.v32147, maskMove56), (EN.Certificate.SharedKeys.v32192, maskMove57), (EN.Certificate.SharedKeys.v32247, maskMove29), (EN.Certificate.SharedKeys.v32313, maskMove30), (EN.Certificate.SharedKeys.v32356, maskMove48), (EN.Certificate.SharedKeys.v32404, maskMove49), (EN.Certificate.SharedKeys.v32452, maskMove31), (EN.Certificate.SharedKeys.v32510, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1470885) 67108864, #[(⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05982, maskMove0), (EN.Certificate.SharedKeys.v21625, maskMove50), (EN.Certificate.SharedKeys.v22055, maskMove51), (EN.Certificate.SharedKeys.v24149, maskMove9), (EN.Certificate.SharedKeys.v24271, maskMove10), (EN.Certificate.SharedKeys.v24678, maskMove38), (EN.Certificate.SharedKeys.v25841, maskMove39), (EN.Certificate.SharedKeys.v26499, maskMove11), (EN.Certificate.SharedKeys.v26730, maskMove12), (EN.Certificate.SharedKeys.v24700, maskMove52), (EN.Certificate.SharedKeys.v25845, maskMove53), (EN.Certificate.SharedKeys.v26502, maskMove13), (EN.Certificate.SharedKeys.v26733, maskMove14), (EN.Certificate.SharedKeys.v30399, maskMove40), (EN.Certificate.SharedKeys.v30429, maskMove41), (EN.Certificate.SharedKeys.v30868, maskMove15), (EN.Certificate.SharedKeys.v30905, maskMove16), (EN.Certificate.SharedKeys.v23491, maskMove54), (EN.Certificate.SharedKeys.v32042, maskMove55), (EN.Certificate.SharedKeys.v32073, maskMove25), (EN.Certificate.SharedKeys.v32114, maskMove26), (EN.Certificate.SharedKeys.v32145, maskMove46), (EN.Certificate.SharedKeys.v32191, maskMove47), (EN.Certificate.SharedKeys.v32246, maskMove27), (EN.Certificate.SharedKeys.v32312, maskMove28), (EN.Certificate.SharedKeys.v32147, maskMove56), (EN.Certificate.SharedKeys.v32192, maskMove57), (EN.Certificate.SharedKeys.v32247, maskMove29), (EN.Certificate.SharedKeys.v32313, maskMove30), (EN.Certificate.SharedKeys.v32356, maskMove48), (EN.Certificate.SharedKeys.v32404, maskMove49), (EN.Certificate.SharedKeys.v32452, maskMove31), (EN.Certificate.SharedKeys.v32510, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-828065) 33554432, #[(⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05981, maskMove0), (EN.Certificate.SharedKeys.v22044, maskMove58), (EN.Certificate.SharedKeys.v25129, maskMove96), (EN.Certificate.SharedKeys.v24547, maskMove17), (EN.Certificate.SharedKeys.v25161, maskMove18), (EN.Certificate.SharedKeys.v27402, maskMove42), (EN.Certificate.SharedKeys.v28261, maskMove97), (EN.Certificate.SharedKeys.v27515, maskMove19), (EN.Certificate.SharedKeys.v28318, maskMove20), (EN.Certificate.SharedKeys.v27413, maskMove60), (EN.Certificate.SharedKeys.v28268, maskMove98), (EN.Certificate.SharedKeys.v27530, maskMove21), (EN.Certificate.SharedKeys.v28335, maskMove22), (EN.Certificate.SharedKeys.v31296, maskMove100), (EN.Certificate.SharedKeys.v31322, maskMove45), (EN.Certificate.SharedKeys.v31632, maskMove99), (EN.Certificate.SharedKeys.v31664, maskMove24), (EN.Certificate.SharedKeys.v23491, maskMove54), (EN.Certificate.SharedKeys.v32042, maskMove55), (EN.Certificate.SharedKeys.v32073, maskMove25), (EN.Certificate.SharedKeys.v32114, maskMove26), (EN.Certificate.SharedKeys.v32145, maskMove46), (EN.Certificate.SharedKeys.v32191, maskMove47), (EN.Certificate.SharedKeys.v32246, maskMove27), (EN.Certificate.SharedKeys.v32312, maskMove28), (EN.Certificate.SharedKeys.v32147, maskMove56), (EN.Certificate.SharedKeys.v32192, maskMove57), (EN.Certificate.SharedKeys.v32247, maskMove29), (EN.Certificate.SharedKeys.v32313, maskMove30), (EN.Certificate.SharedKeys.v32356, maskMove48), (EN.Certificate.SharedKeys.v32404, maskMove49), (EN.Certificate.SharedKeys.v32452, maskMove31), (EN.Certificate.SharedKeys.v32510, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-51879) 1048576, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01850, maskMove0), (EN.Certificate.SharedKeys.v05992, maskMove1), (EN.Certificate.SharedKeys.v12296, maskMove2), (EN.Certificate.SharedKeys.v07261, maskMove3), (EN.Certificate.SharedKeys.v12397, maskMove4), (EN.Certificate.SharedKeys.v09571, maskMove5), (EN.Certificate.SharedKeys.v12550, maskMove6), (EN.Certificate.SharedKeys.v09943, maskMove7), (EN.Certificate.SharedKeys.v12705, maskMove8), (EN.Certificate.SharedKeys.v09571, maskMove9), (EN.Certificate.SharedKeys.v12550, maskMove10), (EN.Certificate.SharedKeys.v09943, maskMove11), (EN.Certificate.SharedKeys.v12705, maskMove12), (EN.Certificate.SharedKeys.v12810, maskMove13), (EN.Certificate.SharedKeys.v12967, maskMove14), (EN.Certificate.SharedKeys.v13119, maskMove15), (EN.Certificate.SharedKeys.v13326, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3563663) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01856, maskMove0), (EN.Certificate.SharedKeys.v04772, maskMove17), (EN.Certificate.SharedKeys.v06082, maskMove18), (EN.Certificate.SharedKeys.v07151, maskMove19), (EN.Certificate.SharedKeys.v08671, maskMove20), (EN.Certificate.SharedKeys.v07151, maskMove21), (EN.Certificate.SharedKeys.v08671, maskMove22), (EN.Certificate.SharedKeys.v11949, maskMove23), (EN.Certificate.SharedKeys.v12031, maskMove24), (EN.Certificate.SharedKeys.v07261, maskMove3), (EN.Certificate.SharedKeys.v12397, maskMove4), (EN.Certificate.SharedKeys.v09943, maskMove7), (EN.Certificate.SharedKeys.v12705, maskMove8), (EN.Certificate.SharedKeys.v09943, maskMove11), (EN.Certificate.SharedKeys.v12705, maskMove12), (EN.Certificate.SharedKeys.v13119, maskMove15), (EN.Certificate.SharedKeys.v13326, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (443473) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01852, maskMove25), (EN.Certificate.SharedKeys.v05180, maskMove26), (EN.Certificate.SharedKeys.v06222, maskMove27), (EN.Certificate.SharedKeys.v07151, maskMove19), (EN.Certificate.SharedKeys.v08671, maskMove20), (EN.Certificate.SharedKeys.v08545, maskMove28), (EN.Certificate.SharedKeys.v09100, maskMove29), (EN.Certificate.SharedKeys.v11949, maskMove23), (EN.Certificate.SharedKeys.v12031, maskMove24), (EN.Certificate.SharedKeys.v09571, maskMove5), (EN.Certificate.SharedKeys.v12550, maskMove6), (EN.Certificate.SharedKeys.v09943, maskMove7), (EN.Certificate.SharedKeys.v12705, maskMove8), (EN.Certificate.SharedKeys.v12810, maskMove13), (EN.Certificate.SharedKeys.v12967, maskMove14), (EN.Certificate.SharedKeys.v13119, maskMove15), (EN.Certificate.SharedKeys.v13326, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (443473) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-195873) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01860, maskMove0), (EN.Certificate.SharedKeys.v04499, maskMove30), (EN.Certificate.SharedKeys.v06082, maskMove18), (EN.Certificate.SharedKeys.v06222, maskMove27), (EN.Certificate.SharedKeys.v08671, maskMove20), (EN.Certificate.SharedKeys.v06222, maskMove31), (EN.Certificate.SharedKeys.v08671, maskMove22), (EN.Certificate.SharedKeys.v09100, maskMove29), (EN.Certificate.SharedKeys.v12031, maskMove24), (EN.Certificate.SharedKeys.v12296, maskMove2), (EN.Certificate.SharedKeys.v12397, maskMove4), (EN.Certificate.SharedKeys.v12550, maskMove6), (EN.Certificate.SharedKeys.v12705, maskMove8), (EN.Certificate.SharedKeys.v12550, maskMove10), (EN.Certificate.SharedKeys.v12705, maskMove12), (EN.Certificate.SharedKeys.v12967, maskMove14), (EN.Certificate.SharedKeys.v13326, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (640105) 67108864, #[(⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05992, maskMove32), (EN.Certificate.SharedKeys.v16513, maskMove33), (EN.Certificate.SharedKeys.v17281, maskMove34), (EN.Certificate.SharedKeys.v18619, maskMove35), (EN.Certificate.SharedKeys.v19519, maskMove36), (EN.Certificate.SharedKeys.v18619, maskMove37), (EN.Certificate.SharedKeys.v19519, maskMove38), (EN.Certificate.SharedKeys.v22895, maskMove39), (EN.Certificate.SharedKeys.v23253, maskMove40), (EN.Certificate.SharedKeys.v22053, maskMove41), (EN.Certificate.SharedKeys.v24272, maskMove42), (EN.Certificate.SharedKeys.v25844, maskMove43), (EN.Certificate.SharedKeys.v26732, maskMove44), (EN.Certificate.SharedKeys.v25844, maskMove45), (EN.Certificate.SharedKeys.v26732, maskMove46), (EN.Certificate.SharedKeys.v30430, maskMove47), (EN.Certificate.SharedKeys.v30906, maskMove48), (EN.Certificate.SharedKeys.v25133, maskMove49), (EN.Certificate.SharedKeys.v25174, maskMove50), (EN.Certificate.SharedKeys.v28273, maskMove51), (EN.Certificate.SharedKeys.v28342, maskMove52), (EN.Certificate.SharedKeys.v28273, maskMove53), (EN.Certificate.SharedKeys.v28342, maskMove54), (EN.Certificate.SharedKeys.v31323, maskMove55), (EN.Certificate.SharedKeys.v31665, maskMove56), (EN.Certificate.SharedKeys.v32043, maskMove57), (EN.Certificate.SharedKeys.v32115, maskMove58), (EN.Certificate.SharedKeys.v32193, maskMove59), (EN.Certificate.SharedKeys.v32314, maskMove60), (EN.Certificate.SharedKeys.v32193, maskMove61), (EN.Certificate.SharedKeys.v32314, maskMove62), (EN.Certificate.SharedKeys.v32405, maskMove63), (EN.Certificate.SharedKeys.v32511, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1088001) 33554432, #[(⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05991, maskMove32), (EN.Certificate.SharedKeys.v16731, maskMove65), (EN.Certificate.SharedKeys.v17281, maskMove34), (EN.Certificate.SharedKeys.v19384, maskMove66), (EN.Certificate.SharedKeys.v19519, maskMove36), (EN.Certificate.SharedKeys.v19384, maskMove67), (EN.Certificate.SharedKeys.v19519, maskMove38), (EN.Certificate.SharedKeys.v23202, maskMove68), (EN.Certificate.SharedKeys.v23253, maskMove40), (EN.Certificate.SharedKeys.v24148, maskMove69), (EN.Certificate.SharedKeys.v24272, maskMove42), (EN.Certificate.SharedKeys.v26501, maskMove70), (EN.Certificate.SharedKeys.v26732, maskMove44), (EN.Certificate.SharedKeys.v26501, maskMove71), (EN.Certificate.SharedKeys.v26732, maskMove46), (EN.Certificate.SharedKeys.v30869, maskMove72), (EN.Certificate.SharedKeys.v30906, maskMove48), (EN.Certificate.SharedKeys.v24553, maskMove73), (EN.Certificate.SharedKeys.v25174, maskMove50), (EN.Certificate.SharedKeys.v27536, maskMove74), (EN.Certificate.SharedKeys.v28342, maskMove52), (EN.Certificate.SharedKeys.v27536, maskMove75), (EN.Certificate.SharedKeys.v28342, maskMove54), (EN.Certificate.SharedKeys.v31633, maskMove76), (EN.Certificate.SharedKeys.v31665, maskMove56), (EN.Certificate.SharedKeys.v32059, maskMove77), (EN.Certificate.SharedKeys.v32115, maskMove58), (EN.Certificate.SharedKeys.v32248, maskMove78), (EN.Certificate.SharedKeys.v32314, maskMove60), (EN.Certificate.SharedKeys.v32248, maskMove79), (EN.Certificate.SharedKeys.v32314, maskMove62), (EN.Certificate.SharedKeys.v32453, maskMove80), (EN.Certificate.SharedKeys.v32511, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-190737) 67108864, #[(⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05990, maskMove81), (EN.Certificate.SharedKeys.v18011, maskMove82), (EN.Certificate.SharedKeys.v18619, maskMove35), (EN.Certificate.SharedKeys.v19384, maskMove66), (EN.Certificate.SharedKeys.v19519, maskMove36), (EN.Certificate.SharedKeys.v22657, maskMove83), (EN.Certificate.SharedKeys.v22895, maskMove39), (EN.Certificate.SharedKeys.v23202, maskMove68), (EN.Certificate.SharedKeys.v23253, maskMove40), (EN.Certificate.SharedKeys.v24697, maskMove84), (EN.Certificate.SharedKeys.v25844, maskMove43), (EN.Certificate.SharedKeys.v26501, maskMove70), (EN.Certificate.SharedKeys.v26732, maskMove44), (EN.Certificate.SharedKeys.v30400, maskMove85), (EN.Certificate.SharedKeys.v30430, maskMove47), (EN.Certificate.SharedKeys.v30869, maskMove72), (EN.Certificate.SharedKeys.v30906, maskMove48), (EN.Certificate.SharedKeys.v27408, maskMove86), (EN.Certificate.SharedKeys.v28273, maskMove51), (EN.Certificate.SharedKeys.v27536, maskMove74), (EN.Certificate.SharedKeys.v28342, maskMove52), (EN.Certificate.SharedKeys.v31297, maskMove87), (EN.Certificate.SharedKeys.v31323, maskMove55), (EN.Certificate.SharedKeys.v31633, maskMove76), (EN.Certificate.SharedKeys.v31665, maskMove56), (EN.Certificate.SharedKeys.v32130, maskMove88), (EN.Certificate.SharedKeys.v32193, maskMove59), (EN.Certificate.SharedKeys.v32248, maskMove78), (EN.Certificate.SharedKeys.v32314, maskMove60), (EN.Certificate.SharedKeys.v32357, maskMove89), (EN.Certificate.SharedKeys.v32405, maskMove63), (EN.Certificate.SharedKeys.v32453, maskMove80), (EN.Certificate.SharedKeys.v32511, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-190737) 67108864, #[(⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (404461) 67108864, #[(⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05989, maskMove32), (EN.Certificate.SharedKeys.v21622, maskMove90), (EN.Certificate.SharedKeys.v22053, maskMove41), (EN.Certificate.SharedKeys.v24148, maskMove69), (EN.Certificate.SharedKeys.v24272, maskMove42), (EN.Certificate.SharedKeys.v24697, maskMove84), (EN.Certificate.SharedKeys.v25844, maskMove43), (EN.Certificate.SharedKeys.v26501, maskMove70), (EN.Certificate.SharedKeys.v26732, maskMove44), (EN.Certificate.SharedKeys.v24697, maskMove91), (EN.Certificate.SharedKeys.v25844, maskMove45), (EN.Certificate.SharedKeys.v26501, maskMove71), (EN.Certificate.SharedKeys.v26732, maskMove46), (EN.Certificate.SharedKeys.v30400, maskMove85), (EN.Certificate.SharedKeys.v30430, maskMove47), (EN.Certificate.SharedKeys.v30869, maskMove72), (EN.Certificate.SharedKeys.v30906, maskMove48), (EN.Certificate.SharedKeys.v23483, maskMove92), (EN.Certificate.SharedKeys.v32043, maskMove57), (EN.Certificate.SharedKeys.v32059, maskMove77), (EN.Certificate.SharedKeys.v32115, maskMove58), (EN.Certificate.SharedKeys.v32130, maskMove88), (EN.Certificate.SharedKeys.v32193, maskMove59), (EN.Certificate.SharedKeys.v32248, maskMove78), (EN.Certificate.SharedKeys.v32314, maskMove60), (EN.Certificate.SharedKeys.v32130, maskMove93), (EN.Certificate.SharedKeys.v32193, maskMove61), (EN.Certificate.SharedKeys.v32248, maskMove79), (EN.Certificate.SharedKeys.v32314, maskMove62), (EN.Certificate.SharedKeys.v32357, maskMove89), (EN.Certificate.SharedKeys.v32405, maskMove63), (EN.Certificate.SharedKeys.v32453, maskMove80), (EN.Certificate.SharedKeys.v32511, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1629127) 67108864, #[(⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05988, maskMove32), (EN.Certificate.SharedKeys.v22040, maskMove94), (EN.Certificate.SharedKeys.v25133, maskMove49), (EN.Certificate.SharedKeys.v24553, maskMove73), (EN.Certificate.SharedKeys.v25174, maskMove50), (EN.Certificate.SharedKeys.v27408, maskMove86), (EN.Certificate.SharedKeys.v28273, maskMove51), (EN.Certificate.SharedKeys.v27536, maskMove74), (EN.Certificate.SharedKeys.v28342, maskMove52), (EN.Certificate.SharedKeys.v27408, maskMove95), (EN.Certificate.SharedKeys.v28273, maskMove53), (EN.Certificate.SharedKeys.v27536, maskMove75), (EN.Certificate.SharedKeys.v28342, maskMove54), (EN.Certificate.SharedKeys.v31297, maskMove87), (EN.Certificate.SharedKeys.v31323, maskMove55), (EN.Certificate.SharedKeys.v31633, maskMove76), (EN.Certificate.SharedKeys.v31665, maskMove56), (EN.Certificate.SharedKeys.v23483, maskMove92), (EN.Certificate.SharedKeys.v32043, maskMove57), (EN.Certificate.SharedKeys.v32059, maskMove77), (EN.Certificate.SharedKeys.v32115, maskMove58), (EN.Certificate.SharedKeys.v32130, maskMove88), (EN.Certificate.SharedKeys.v32193, maskMove59), (EN.Certificate.SharedKeys.v32248, maskMove78), (EN.Certificate.SharedKeys.v32314, maskMove60), (EN.Certificate.SharedKeys.v32130, maskMove93), (EN.Certificate.SharedKeys.v32193, maskMove61), (EN.Certificate.SharedKeys.v32248, maskMove79), (EN.Certificate.SharedKeys.v32314, maskMove62), (EN.Certificate.SharedKeys.v32357, maskMove89), (EN.Certificate.SharedKeys.v32405, maskMove63), (EN.Certificate.SharedKeys.v32453, maskMove80), (EN.Certificate.SharedKeys.v32511, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-8499365) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01940, maskMove0), (EN.Certificate.SharedKeys.v05998, maskMove1), (EN.Certificate.SharedKeys.v12317, maskMove2), (EN.Certificate.SharedKeys.v07290, maskMove3), (EN.Certificate.SharedKeys.v12419, maskMove4), (EN.Certificate.SharedKeys.v09590, maskMove96), (EN.Certificate.SharedKeys.v12579, maskMove6), (EN.Certificate.SharedKeys.v10027, maskMove7), (EN.Certificate.SharedKeys.v12743, maskMove97), (EN.Certificate.SharedKeys.v09590, maskMove98), (EN.Certificate.SharedKeys.v12579, maskMove10), (EN.Certificate.SharedKeys.v10027, maskMove11), (EN.Certificate.SharedKeys.v12743, maskMove99), (EN.Certificate.SharedKeys.v12823, maskMove100), (EN.Certificate.SharedKeys.v12999, maskMove14), (EN.Certificate.SharedKeys.v13132, maskMove101), (EN.Certificate.SharedKeys.v13358, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1247377) 33554432, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01946, maskMove0), (EN.Certificate.SharedKeys.v04842, maskMove17), (EN.Certificate.SharedKeys.v06157, maskMove18), (EN.Certificate.SharedKeys.v07205, maskMove19), (EN.Certificate.SharedKeys.v08797, maskMove20), (EN.Certificate.SharedKeys.v07205, maskMove21), (EN.Certificate.SharedKeys.v08797, maskMove22), (EN.Certificate.SharedKeys.v11977, maskMove23), (EN.Certificate.SharedKeys.v12080, maskMove24), (EN.Certificate.SharedKeys.v07290, maskMove3), (EN.Certificate.SharedKeys.v12419, maskMove4), (EN.Certificate.SharedKeys.v10027, maskMove7), (EN.Certificate.SharedKeys.v12743, maskMove97), (EN.Certificate.SharedKeys.v10027, maskMove11), (EN.Certificate.SharedKeys.v12743, maskMove99), (EN.Certificate.SharedKeys.v13132, maskMove101), (EN.Certificate.SharedKeys.v13358, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1042597) 33554432, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01942, maskMove25), (EN.Certificate.SharedKeys.v05131, maskMove26), (EN.Certificate.SharedKeys.v06313, maskMove27), (EN.Certificate.SharedKeys.v07205, maskMove19), (EN.Certificate.SharedKeys.v08797, maskMove20), (EN.Certificate.SharedKeys.v08577, maskMove28), (EN.Certificate.SharedKeys.v09131, maskMove29), (EN.Certificate.SharedKeys.v11977, maskMove23), (EN.Certificate.SharedKeys.v12080, maskMove24), (EN.Certificate.SharedKeys.v09590, maskMove96), (EN.Certificate.SharedKeys.v12579, maskMove6), (EN.Certificate.SharedKeys.v10027, maskMove7), (EN.Certificate.SharedKeys.v12743, maskMove97), (EN.Certificate.SharedKeys.v12823, maskMove100), (EN.Certificate.SharedKeys.v12999, maskMove14), (EN.Certificate.SharedKeys.v13132, maskMove101), (EN.Certificate.SharedKeys.v13358, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1042597) 33554432, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3248585) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01950, maskMove0), (EN.Certificate.SharedKeys.v04534, maskMove30), (EN.Certificate.SharedKeys.v06157, maskMove18), (EN.Certificate.SharedKeys.v06313, maskMove27), (EN.Certificate.SharedKeys.v08797, maskMove20), (EN.Certificate.SharedKeys.v06313, maskMove31), (EN.Certificate.SharedKeys.v08797, maskMove22), (EN.Certificate.SharedKeys.v09131, maskMove29), (EN.Certificate.SharedKeys.v12080, maskMove24), (EN.Certificate.SharedKeys.v12317, maskMove2), (EN.Certificate.SharedKeys.v12419, maskMove4), (EN.Certificate.SharedKeys.v12579, maskMove6), (EN.Certificate.SharedKeys.v12743, maskMove97), (EN.Certificate.SharedKeys.v12579, maskMove10), (EN.Certificate.SharedKeys.v12743, maskMove99), (EN.Certificate.SharedKeys.v12999, maskMove14), (EN.Certificate.SharedKeys.v13358, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06688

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
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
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
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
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
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  source := 1182200
  destination := 44466
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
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
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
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
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 133592
  destination := 6826
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (236543) 33554432, #[(⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05998, maskMove0), (EN.Certificate.SharedKeys.v16514, maskMove1), (EN.Certificate.SharedKeys.v17283, maskMove2), (EN.Certificate.SharedKeys.v18616, maskMove3), (EN.Certificate.SharedKeys.v19521, maskMove4), (EN.Certificate.SharedKeys.v18616, maskMove5), (EN.Certificate.SharedKeys.v19521, maskMove6), (EN.Certificate.SharedKeys.v22896, maskMove7), (EN.Certificate.SharedKeys.v23255, maskMove8), (EN.Certificate.SharedKeys.v22056, maskMove9), (EN.Certificate.SharedKeys.v24274, maskMove10), (EN.Certificate.SharedKeys.v25843, maskMove11), (EN.Certificate.SharedKeys.v26735, maskMove12), (EN.Certificate.SharedKeys.v25843, maskMove13), (EN.Certificate.SharedKeys.v26735, maskMove14), (EN.Certificate.SharedKeys.v30431, maskMove15), (EN.Certificate.SharedKeys.v30907, maskMove16), (EN.Certificate.SharedKeys.v25135, maskMove17), (EN.Certificate.SharedKeys.v25187, maskMove18), (EN.Certificate.SharedKeys.v28276, maskMove19), (EN.Certificate.SharedKeys.v28359, maskMove20), (EN.Certificate.SharedKeys.v28276, maskMove21), (EN.Certificate.SharedKeys.v28359, maskMove22), (EN.Certificate.SharedKeys.v31324, maskMove23), (EN.Certificate.SharedKeys.v31666, maskMove24), (EN.Certificate.SharedKeys.v32044, maskMove25), (EN.Certificate.SharedKeys.v32116, maskMove26), (EN.Certificate.SharedKeys.v32194, maskMove27), (EN.Certificate.SharedKeys.v32315, maskMove28), (EN.Certificate.SharedKeys.v32194, maskMove29), (EN.Certificate.SharedKeys.v32315, maskMove30), (EN.Certificate.SharedKeys.v32406, maskMove31), (EN.Certificate.SharedKeys.v32512, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (871155) 67108864, #[(⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05997, maskMove0), (EN.Certificate.SharedKeys.v16740, maskMove33), (EN.Certificate.SharedKeys.v17283, maskMove2), (EN.Certificate.SharedKeys.v19385, maskMove34), (EN.Certificate.SharedKeys.v19521, maskMove4), (EN.Certificate.SharedKeys.v19385, maskMove35), (EN.Certificate.SharedKeys.v19521, maskMove6), (EN.Certificate.SharedKeys.v23203, maskMove36), (EN.Certificate.SharedKeys.v23255, maskMove8), (EN.Certificate.SharedKeys.v24152, maskMove37), (EN.Certificate.SharedKeys.v24274, maskMove10), (EN.Certificate.SharedKeys.v26504, maskMove38), (EN.Certificate.SharedKeys.v26735, maskMove12), (EN.Certificate.SharedKeys.v26504, maskMove39), (EN.Certificate.SharedKeys.v26735, maskMove14), (EN.Certificate.SharedKeys.v30870, maskMove40), (EN.Certificate.SharedKeys.v30907, maskMove16), (EN.Certificate.SharedKeys.v24560, maskMove41), (EN.Certificate.SharedKeys.v25187, maskMove18), (EN.Certificate.SharedKeys.v27547, maskMove42), (EN.Certificate.SharedKeys.v28359, maskMove20), (EN.Certificate.SharedKeys.v27547, maskMove43), (EN.Certificate.SharedKeys.v28359, maskMove22), (EN.Certificate.SharedKeys.v31634, maskMove44), (EN.Certificate.SharedKeys.v31666, maskMove24), (EN.Certificate.SharedKeys.v32074, maskMove45), (EN.Certificate.SharedKeys.v32116, maskMove26), (EN.Certificate.SharedKeys.v32249, maskMove46), (EN.Certificate.SharedKeys.v32315, maskMove28), (EN.Certificate.SharedKeys.v32249, maskMove47), (EN.Certificate.SharedKeys.v32315, maskMove30), (EN.Certificate.SharedKeys.v32454, maskMove48), (EN.Certificate.SharedKeys.v32512, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-99451) 16777216, #[(⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05996, maskMove49), (EN.Certificate.SharedKeys.v18000, maskMove50), (EN.Certificate.SharedKeys.v18616, maskMove3), (EN.Certificate.SharedKeys.v19385, maskMove34), (EN.Certificate.SharedKeys.v19521, maskMove4), (EN.Certificate.SharedKeys.v22658, maskMove51), (EN.Certificate.SharedKeys.v22896, maskMove7), (EN.Certificate.SharedKeys.v23203, maskMove36), (EN.Certificate.SharedKeys.v23255, maskMove8), (EN.Certificate.SharedKeys.v24685, maskMove52), (EN.Certificate.SharedKeys.v25843, maskMove11), (EN.Certificate.SharedKeys.v26504, maskMove38), (EN.Certificate.SharedKeys.v26735, maskMove12), (EN.Certificate.SharedKeys.v30401, maskMove53), (EN.Certificate.SharedKeys.v30431, maskMove15), (EN.Certificate.SharedKeys.v30870, maskMove40), (EN.Certificate.SharedKeys.v30907, maskMove16), (EN.Certificate.SharedKeys.v27414, maskMove54), (EN.Certificate.SharedKeys.v28276, maskMove19), (EN.Certificate.SharedKeys.v27547, maskMove42), (EN.Certificate.SharedKeys.v28359, maskMove20), (EN.Certificate.SharedKeys.v31298, maskMove55), (EN.Certificate.SharedKeys.v31324, maskMove23), (EN.Certificate.SharedKeys.v31634, maskMove44), (EN.Certificate.SharedKeys.v31666, maskMove24), (EN.Certificate.SharedKeys.v32146, maskMove56), (EN.Certificate.SharedKeys.v32194, maskMove27), (EN.Certificate.SharedKeys.v32249, maskMove46), (EN.Certificate.SharedKeys.v32315, maskMove28), (EN.Certificate.SharedKeys.v32358, maskMove57), (EN.Certificate.SharedKeys.v32406, maskMove31), (EN.Certificate.SharedKeys.v32454, maskMove48), (EN.Certificate.SharedKeys.v32512, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-99451) 16777216, #[(⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-439565) 33554432, #[(⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05995, maskMove0), (EN.Certificate.SharedKeys.v21626, maskMove58), (EN.Certificate.SharedKeys.v22056, maskMove9), (EN.Certificate.SharedKeys.v24152, maskMove37), (EN.Certificate.SharedKeys.v24274, maskMove10), (EN.Certificate.SharedKeys.v24685, maskMove52), (EN.Certificate.SharedKeys.v25843, maskMove11), (EN.Certificate.SharedKeys.v26504, maskMove38), (EN.Certificate.SharedKeys.v26735, maskMove12), (EN.Certificate.SharedKeys.v24685, maskMove59), (EN.Certificate.SharedKeys.v25843, maskMove13), (EN.Certificate.SharedKeys.v26504, maskMove39), (EN.Certificate.SharedKeys.v26735, maskMove14), (EN.Certificate.SharedKeys.v30401, maskMove53), (EN.Certificate.SharedKeys.v30431, maskMove15), (EN.Certificate.SharedKeys.v30870, maskMove40), (EN.Certificate.SharedKeys.v30907, maskMove16), (EN.Certificate.SharedKeys.v23492, maskMove60), (EN.Certificate.SharedKeys.v32044, maskMove25), (EN.Certificate.SharedKeys.v32074, maskMove45), (EN.Certificate.SharedKeys.v32116, maskMove26), (EN.Certificate.SharedKeys.v32146, maskMove56), (EN.Certificate.SharedKeys.v32194, maskMove27), (EN.Certificate.SharedKeys.v32249, maskMove46), (EN.Certificate.SharedKeys.v32315, maskMove28), (EN.Certificate.SharedKeys.v32146, maskMove61), (EN.Certificate.SharedKeys.v32194, maskMove29), (EN.Certificate.SharedKeys.v32249, maskMove47), (EN.Certificate.SharedKeys.v32315, maskMove30), (EN.Certificate.SharedKeys.v32358, maskMove57), (EN.Certificate.SharedKeys.v32406, maskMove31), (EN.Certificate.SharedKeys.v32454, maskMove48), (EN.Certificate.SharedKeys.v32512, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-138943) 16777216, #[(⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05994, maskMove0), (EN.Certificate.SharedKeys.v22045, maskMove62), (EN.Certificate.SharedKeys.v25135, maskMove17), (EN.Certificate.SharedKeys.v24560, maskMove41), (EN.Certificate.SharedKeys.v25187, maskMove18), (EN.Certificate.SharedKeys.v27414, maskMove54), (EN.Certificate.SharedKeys.v28276, maskMove19), (EN.Certificate.SharedKeys.v27547, maskMove42), (EN.Certificate.SharedKeys.v28359, maskMove20), (EN.Certificate.SharedKeys.v27414, maskMove63), (EN.Certificate.SharedKeys.v28276, maskMove21), (EN.Certificate.SharedKeys.v27547, maskMove43), (EN.Certificate.SharedKeys.v28359, maskMove22), (EN.Certificate.SharedKeys.v31298, maskMove55), (EN.Certificate.SharedKeys.v31324, maskMove23), (EN.Certificate.SharedKeys.v31634, maskMove44), (EN.Certificate.SharedKeys.v31666, maskMove24), (EN.Certificate.SharedKeys.v23492, maskMove60), (EN.Certificate.SharedKeys.v32044, maskMove25), (EN.Certificate.SharedKeys.v32074, maskMove45), (EN.Certificate.SharedKeys.v32116, maskMove26), (EN.Certificate.SharedKeys.v32146, maskMove56), (EN.Certificate.SharedKeys.v32194, maskMove27), (EN.Certificate.SharedKeys.v32249, maskMove46), (EN.Certificate.SharedKeys.v32315, maskMove28), (EN.Certificate.SharedKeys.v32146, maskMove61), (EN.Certificate.SharedKeys.v32194, maskMove29), (EN.Certificate.SharedKeys.v32249, maskMove47), (EN.Certificate.SharedKeys.v32315, maskMove30), (EN.Certificate.SharedKeys.v32358, maskMove57), (EN.Certificate.SharedKeys.v32406, maskMove31), (EN.Certificate.SharedKeys.v32454, maskMove48), (EN.Certificate.SharedKeys.v32512, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (249961) 8388608, #[(⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06004, maskMove0), (EN.Certificate.SharedKeys.v16515, maskMove1), (EN.Certificate.SharedKeys.v17284, maskMove2), (EN.Certificate.SharedKeys.v18620, maskMove64), (EN.Certificate.SharedKeys.v19522, maskMove4), (EN.Certificate.SharedKeys.v18620, maskMove65), (EN.Certificate.SharedKeys.v19522, maskMove6), (EN.Certificate.SharedKeys.v22898, maskMove7), (EN.Certificate.SharedKeys.v23256, maskMove8), (EN.Certificate.SharedKeys.v22063, maskMove9), (EN.Certificate.SharedKeys.v24276, maskMove10), (EN.Certificate.SharedKeys.v25847, maskMove66), (EN.Certificate.SharedKeys.v26737, maskMove12), (EN.Certificate.SharedKeys.v25847, maskMove67), (EN.Certificate.SharedKeys.v26737, maskMove14), (EN.Certificate.SharedKeys.v30432, maskMove15), (EN.Certificate.SharedKeys.v30908, maskMove16), (EN.Certificate.SharedKeys.v25125, maskMove17), (EN.Certificate.SharedKeys.v25182, maskMove18), (EN.Certificate.SharedKeys.v28265, maskMove19), (EN.Certificate.SharedKeys.v28352, maskMove20), (EN.Certificate.SharedKeys.v28265, maskMove21), (EN.Certificate.SharedKeys.v28352, maskMove22), (EN.Certificate.SharedKeys.v31325, maskMove23), (EN.Certificate.SharedKeys.v31667, maskMove24), (EN.Certificate.SharedKeys.v32045, maskMove25), (EN.Certificate.SharedKeys.v32117, maskMove26), (EN.Certificate.SharedKeys.v32195, maskMove27), (EN.Certificate.SharedKeys.v32316, maskMove28), (EN.Certificate.SharedKeys.v32195, maskMove29), (EN.Certificate.SharedKeys.v32316, maskMove30), (EN.Certificate.SharedKeys.v32407, maskMove31), (EN.Certificate.SharedKeys.v32513, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-392507) 4194304, #[(⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06003, maskMove0), (EN.Certificate.SharedKeys.v16741, maskMove33), (EN.Certificate.SharedKeys.v17284, maskMove2), (EN.Certificate.SharedKeys.v19386, maskMove34), (EN.Certificate.SharedKeys.v19522, maskMove4), (EN.Certificate.SharedKeys.v19386, maskMove35), (EN.Certificate.SharedKeys.v19522, maskMove6), (EN.Certificate.SharedKeys.v23204, maskMove36), (EN.Certificate.SharedKeys.v23256, maskMove8), (EN.Certificate.SharedKeys.v24153, maskMove37), (EN.Certificate.SharedKeys.v24276, maskMove10), (EN.Certificate.SharedKeys.v26506, maskMove38), (EN.Certificate.SharedKeys.v26737, maskMove12), (EN.Certificate.SharedKeys.v26506, maskMove39), (EN.Certificate.SharedKeys.v26737, maskMove14), (EN.Certificate.SharedKeys.v30871, maskMove40), (EN.Certificate.SharedKeys.v30908, maskMove16), (EN.Certificate.SharedKeys.v24555, maskMove41), (EN.Certificate.SharedKeys.v25182, maskMove18), (EN.Certificate.SharedKeys.v27540, maskMove42), (EN.Certificate.SharedKeys.v28352, maskMove20), (EN.Certificate.SharedKeys.v27540, maskMove43), (EN.Certificate.SharedKeys.v28352, maskMove22), (EN.Certificate.SharedKeys.v31627, maskMove68), (EN.Certificate.SharedKeys.v31667, maskMove24), (EN.Certificate.SharedKeys.v32075, maskMove69), (EN.Certificate.SharedKeys.v32117, maskMove26), (EN.Certificate.SharedKeys.v32250, maskMove46), (EN.Certificate.SharedKeys.v32316, maskMove28), (EN.Certificate.SharedKeys.v32250, maskMove47), (EN.Certificate.SharedKeys.v32316, maskMove30), (EN.Certificate.SharedKeys.v32455, maskMove48), (EN.Certificate.SharedKeys.v32513, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-19997) 33554432, #[(⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06002, maskMove49), (EN.Certificate.SharedKeys.v18013, maskMove50), (EN.Certificate.SharedKeys.v18620, maskMove64), (EN.Certificate.SharedKeys.v19386, maskMove34), (EN.Certificate.SharedKeys.v19522, maskMove4), (EN.Certificate.SharedKeys.v22660, maskMove51), (EN.Certificate.SharedKeys.v22898, maskMove7), (EN.Certificate.SharedKeys.v23204, maskMove36), (EN.Certificate.SharedKeys.v23256, maskMove8), (EN.Certificate.SharedKeys.v24708, maskMove52), (EN.Certificate.SharedKeys.v25847, maskMove66), (EN.Certificate.SharedKeys.v26506, maskMove38), (EN.Certificate.SharedKeys.v26737, maskMove12), (EN.Certificate.SharedKeys.v30402, maskMove53), (EN.Certificate.SharedKeys.v30432, maskMove15), (EN.Certificate.SharedKeys.v30871, maskMove40), (EN.Certificate.SharedKeys.v30908, maskMove16), (EN.Certificate.SharedKeys.v27415, maskMove70), (EN.Certificate.SharedKeys.v28265, maskMove19), (EN.Certificate.SharedKeys.v27540, maskMove42), (EN.Certificate.SharedKeys.v28352, maskMove20), (EN.Certificate.SharedKeys.v31292, maskMove71), (EN.Certificate.SharedKeys.v31325, maskMove23), (EN.Certificate.SharedKeys.v31627, maskMove68), (EN.Certificate.SharedKeys.v31667, maskMove24), (EN.Certificate.SharedKeys.v32148, maskMove72), (EN.Certificate.SharedKeys.v32195, maskMove27), (EN.Certificate.SharedKeys.v32250, maskMove46), (EN.Certificate.SharedKeys.v32316, maskMove28), (EN.Certificate.SharedKeys.v32359, maskMove57), (EN.Certificate.SharedKeys.v32407, maskMove31), (EN.Certificate.SharedKeys.v32455, maskMove48), (EN.Certificate.SharedKeys.v32513, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-19997) 33554432, #[(⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2589273) 67108864, #[(⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06001, maskMove0), (EN.Certificate.SharedKeys.v21636, maskMove58), (EN.Certificate.SharedKeys.v22063, maskMove9), (EN.Certificate.SharedKeys.v24153, maskMove37), (EN.Certificate.SharedKeys.v24276, maskMove10), (EN.Certificate.SharedKeys.v24708, maskMove52), (EN.Certificate.SharedKeys.v25847, maskMove66), (EN.Certificate.SharedKeys.v26506, maskMove38), (EN.Certificate.SharedKeys.v26737, maskMove12), (EN.Certificate.SharedKeys.v24708, maskMove59), (EN.Certificate.SharedKeys.v25847, maskMove67), (EN.Certificate.SharedKeys.v26506, maskMove39), (EN.Certificate.SharedKeys.v26737, maskMove14), (EN.Certificate.SharedKeys.v30402, maskMove53), (EN.Certificate.SharedKeys.v30432, maskMove15), (EN.Certificate.SharedKeys.v30871, maskMove40), (EN.Certificate.SharedKeys.v30908, maskMove16), (EN.Certificate.SharedKeys.v23493, maskMove60), (EN.Certificate.SharedKeys.v32045, maskMove25), (EN.Certificate.SharedKeys.v32075, maskMove69), (EN.Certificate.SharedKeys.v32117, maskMove26), (EN.Certificate.SharedKeys.v32148, maskMove72), (EN.Certificate.SharedKeys.v32195, maskMove27), (EN.Certificate.SharedKeys.v32250, maskMove46), (EN.Certificate.SharedKeys.v32316, maskMove28), (EN.Certificate.SharedKeys.v32148, maskMove73), (EN.Certificate.SharedKeys.v32195, maskMove29), (EN.Certificate.SharedKeys.v32250, maskMove47), (EN.Certificate.SharedKeys.v32316, maskMove30), (EN.Certificate.SharedKeys.v32359, maskMove57), (EN.Certificate.SharedKeys.v32407, maskMove31), (EN.Certificate.SharedKeys.v32455, maskMove48), (EN.Certificate.SharedKeys.v32513, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2344799) 33554432, #[(⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06000, maskMove0), (EN.Certificate.SharedKeys.v22028, maskMove62), (EN.Certificate.SharedKeys.v25125, maskMove17), (EN.Certificate.SharedKeys.v24555, maskMove41), (EN.Certificate.SharedKeys.v25182, maskMove18), (EN.Certificate.SharedKeys.v27415, maskMove70), (EN.Certificate.SharedKeys.v28265, maskMove19), (EN.Certificate.SharedKeys.v27540, maskMove42), (EN.Certificate.SharedKeys.v28352, maskMove20), (EN.Certificate.SharedKeys.v27415, maskMove74), (EN.Certificate.SharedKeys.v28265, maskMove21), (EN.Certificate.SharedKeys.v27540, maskMove43), (EN.Certificate.SharedKeys.v28352, maskMove22), (EN.Certificate.SharedKeys.v31292, maskMove71), (EN.Certificate.SharedKeys.v31325, maskMove23), (EN.Certificate.SharedKeys.v31627, maskMove68), (EN.Certificate.SharedKeys.v31667, maskMove24), (EN.Certificate.SharedKeys.v23493, maskMove60), (EN.Certificate.SharedKeys.v32045, maskMove25), (EN.Certificate.SharedKeys.v32075, maskMove69), (EN.Certificate.SharedKeys.v32117, maskMove26), (EN.Certificate.SharedKeys.v32148, maskMove72), (EN.Certificate.SharedKeys.v32195, maskMove27), (EN.Certificate.SharedKeys.v32250, maskMove46), (EN.Certificate.SharedKeys.v32316, maskMove28), (EN.Certificate.SharedKeys.v32148, maskMove73), (EN.Certificate.SharedKeys.v32195, maskMove29), (EN.Certificate.SharedKeys.v32250, maskMove47), (EN.Certificate.SharedKeys.v32316, maskMove30), (EN.Certificate.SharedKeys.v32359, maskMove57), (EN.Certificate.SharedKeys.v32407, maskMove31), (EN.Certificate.SharedKeys.v32455, maskMove48), (EN.Certificate.SharedKeys.v32513, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (127061) 1048576, #[(⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06011, maskMove0), (EN.Certificate.SharedKeys.v16517, maskMove1), (EN.Certificate.SharedKeys.v17285, maskMove2), (EN.Certificate.SharedKeys.v18621, maskMove64), (EN.Certificate.SharedKeys.v19523, maskMove4), (EN.Certificate.SharedKeys.v18622, maskMove65), (EN.Certificate.SharedKeys.v19525, maskMove6), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v23258, maskMove8), (EN.Certificate.SharedKeys.v22066, maskMove9), (EN.Certificate.SharedKeys.v24277, maskMove10), (EN.Certificate.SharedKeys.v25848, maskMove66), (EN.Certificate.SharedKeys.v26738, maskMove12), (EN.Certificate.SharedKeys.v25850, maskMove67), (EN.Certificate.SharedKeys.v26741, maskMove14), (EN.Certificate.SharedKeys.v30435, maskMove15), (EN.Certificate.SharedKeys.v30912, maskMove16), (EN.Certificate.SharedKeys.v25128, maskMove17), (EN.Certificate.SharedKeys.v25160, maskMove18), (EN.Certificate.SharedKeys.v28260, maskMove75), (EN.Certificate.SharedKeys.v28317, maskMove20), (EN.Certificate.SharedKeys.v28267, maskMove21), (EN.Certificate.SharedKeys.v28334, maskMove22), (EN.Certificate.SharedKeys.v31328, maskMove23), (EN.Certificate.SharedKeys.v31671, maskMove24), (EN.Certificate.SharedKeys.v32047, maskMove25), (EN.Certificate.SharedKeys.v32118, maskMove26), (EN.Certificate.SharedKeys.v32196, maskMove27), (EN.Certificate.SharedKeys.v32317, maskMove28), (EN.Certificate.SharedKeys.v32197, maskMove29), (EN.Certificate.SharedKeys.v32318, maskMove30), (EN.Certificate.SharedKeys.v32408, maskMove31), (EN.Certificate.SharedKeys.v32514, maskMove32)]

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
  replayPatternAt 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (2652255) 16777216, #[(⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06010, maskMove0), (EN.Certificate.SharedKeys.v16727, maskMove33), (EN.Certificate.SharedKeys.v17285, maskMove2), (EN.Certificate.SharedKeys.v19387, maskMove34), (EN.Certificate.SharedKeys.v19523, maskMove4), (EN.Certificate.SharedKeys.v19388, maskMove35), (EN.Certificate.SharedKeys.v19525, maskMove6), (EN.Certificate.SharedKeys.v23205, maskMove36), (EN.Certificate.SharedKeys.v23258, maskMove8), (EN.Certificate.SharedKeys.v24155, maskMove37), (EN.Certificate.SharedKeys.v24277, maskMove10), (EN.Certificate.SharedKeys.v26507, maskMove38), (EN.Certificate.SharedKeys.v26738, maskMove12), (EN.Certificate.SharedKeys.v26510, maskMove39), (EN.Certificate.SharedKeys.v26741, maskMove14), (EN.Certificate.SharedKeys.v30873, maskMove40), (EN.Certificate.SharedKeys.v30912, maskMove16), (EN.Certificate.SharedKeys.v24546, maskMove41), (EN.Certificate.SharedKeys.v25160, maskMove18), (EN.Certificate.SharedKeys.v27514, maskMove42), (EN.Certificate.SharedKeys.v28317, maskMove20), (EN.Certificate.SharedKeys.v27529, maskMove43), (EN.Certificate.SharedKeys.v28334, maskMove22), (EN.Certificate.SharedKeys.v31630, maskMove68), (EN.Certificate.SharedKeys.v31671, maskMove24), (EN.Certificate.SharedKeys.v32076, maskMove69), (EN.Certificate.SharedKeys.v32118, maskMove26), (EN.Certificate.SharedKeys.v32251, maskMove46), (EN.Certificate.SharedKeys.v32317, maskMove28), (EN.Certificate.SharedKeys.v32252, maskMove47), (EN.Certificate.SharedKeys.v32318, maskMove30), (EN.Certificate.SharedKeys.v32456, maskMove48), (EN.Certificate.SharedKeys.v32514, maskMove32)]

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
  replayPatternAt 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2439807) 67108864, #[(⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06009, maskMove0), (EN.Certificate.SharedKeys.v17995, maskMove50), (EN.Certificate.SharedKeys.v18621, maskMove64), (EN.Certificate.SharedKeys.v19387, maskMove34), (EN.Certificate.SharedKeys.v19523, maskMove4), (EN.Certificate.SharedKeys.v22661, maskMove51), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v23205, maskMove36), (EN.Certificate.SharedKeys.v23258, maskMove8), (EN.Certificate.SharedKeys.v24681, maskMove52), (EN.Certificate.SharedKeys.v25848, maskMove66), (EN.Certificate.SharedKeys.v26507, maskMove38), (EN.Certificate.SharedKeys.v26738, maskMove12), (EN.Certificate.SharedKeys.v30403, maskMove53), (EN.Certificate.SharedKeys.v30435, maskMove15), (EN.Certificate.SharedKeys.v30873, maskMove40), (EN.Certificate.SharedKeys.v30912, maskMove16), (EN.Certificate.SharedKeys.v27401, maskMove70), (EN.Certificate.SharedKeys.v28260, maskMove75), (EN.Certificate.SharedKeys.v27514, maskMove42), (EN.Certificate.SharedKeys.v28317, maskMove20), (EN.Certificate.SharedKeys.v31294, maskMove71), (EN.Certificate.SharedKeys.v31328, maskMove23), (EN.Certificate.SharedKeys.v31630, maskMove68), (EN.Certificate.SharedKeys.v31671, maskMove24), (EN.Certificate.SharedKeys.v32149, maskMove72), (EN.Certificate.SharedKeys.v32196, maskMove27), (EN.Certificate.SharedKeys.v32251, maskMove46), (EN.Certificate.SharedKeys.v32317, maskMove28), (EN.Certificate.SharedKeys.v32360, maskMove57), (EN.Certificate.SharedKeys.v32408, maskMove31), (EN.Certificate.SharedKeys.v32456, maskMove48), (EN.Certificate.SharedKeys.v32514, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (201517) 33554432, #[(⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06008, maskMove0), (EN.Certificate.SharedKeys.v18015, maskMove76), (EN.Certificate.SharedKeys.v18622, maskMove65), (EN.Certificate.SharedKeys.v19388, maskMove35), (EN.Certificate.SharedKeys.v19525, maskMove6), (EN.Certificate.SharedKeys.v22661, maskMove51), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v23205, maskMove36), (EN.Certificate.SharedKeys.v23258, maskMove8), (EN.Certificate.SharedKeys.v24709, maskMove59), (EN.Certificate.SharedKeys.v25850, maskMove67), (EN.Certificate.SharedKeys.v26510, maskMove39), (EN.Certificate.SharedKeys.v26741, maskMove14), (EN.Certificate.SharedKeys.v30403, maskMove53), (EN.Certificate.SharedKeys.v30435, maskMove15), (EN.Certificate.SharedKeys.v30873, maskMove40), (EN.Certificate.SharedKeys.v30912, maskMove16), (EN.Certificate.SharedKeys.v27412, maskMove74), (EN.Certificate.SharedKeys.v28267, maskMove21), (EN.Certificate.SharedKeys.v27529, maskMove43), (EN.Certificate.SharedKeys.v28334, maskMove22), (EN.Certificate.SharedKeys.v31294, maskMove71), (EN.Certificate.SharedKeys.v31328, maskMove23), (EN.Certificate.SharedKeys.v31630, maskMove68), (EN.Certificate.SharedKeys.v31671, maskMove24), (EN.Certificate.SharedKeys.v32150, maskMove73), (EN.Certificate.SharedKeys.v32197, maskMove29), (EN.Certificate.SharedKeys.v32252, maskMove47), (EN.Certificate.SharedKeys.v32318, maskMove30), (EN.Certificate.SharedKeys.v32360, maskMove57), (EN.Certificate.SharedKeys.v32408, maskMove31), (EN.Certificate.SharedKeys.v32456, maskMove48), (EN.Certificate.SharedKeys.v32514, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06704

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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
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
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-457899) 33554432, #[(⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06007, maskMove0), (EN.Certificate.SharedKeys.v21637, maskMove1), (EN.Certificate.SharedKeys.v22066, maskMove2), (EN.Certificate.SharedKeys.v24155, maskMove3), (EN.Certificate.SharedKeys.v24277, maskMove4), (EN.Certificate.SharedKeys.v24681, maskMove5), (EN.Certificate.SharedKeys.v25848, maskMove6), (EN.Certificate.SharedKeys.v26507, maskMove7), (EN.Certificate.SharedKeys.v26738, maskMove8), (EN.Certificate.SharedKeys.v24709, maskMove9), (EN.Certificate.SharedKeys.v25850, maskMove10), (EN.Certificate.SharedKeys.v26510, maskMove11), (EN.Certificate.SharedKeys.v26741, maskMove12), (EN.Certificate.SharedKeys.v30403, maskMove13), (EN.Certificate.SharedKeys.v30435, maskMove14), (EN.Certificate.SharedKeys.v30873, maskMove15), (EN.Certificate.SharedKeys.v30912, maskMove16), (EN.Certificate.SharedKeys.v23495, maskMove17), (EN.Certificate.SharedKeys.v32047, maskMove18), (EN.Certificate.SharedKeys.v32076, maskMove19), (EN.Certificate.SharedKeys.v32118, maskMove20), (EN.Certificate.SharedKeys.v32149, maskMove21), (EN.Certificate.SharedKeys.v32196, maskMove22), (EN.Certificate.SharedKeys.v32251, maskMove23), (EN.Certificate.SharedKeys.v32317, maskMove24), (EN.Certificate.SharedKeys.v32150, maskMove25), (EN.Certificate.SharedKeys.v32197, maskMove26), (EN.Certificate.SharedKeys.v32252, maskMove27), (EN.Certificate.SharedKeys.v32318, maskMove28), (EN.Certificate.SharedKeys.v32360, maskMove29), (EN.Certificate.SharedKeys.v32408, maskMove30), (EN.Certificate.SharedKeys.v32456, maskMove31), (EN.Certificate.SharedKeys.v32514, maskMove32)]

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
  replayPatternAt 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (5335135) 67108864, #[(⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06006, maskMove0), (EN.Certificate.SharedKeys.v22032, maskMove33), (EN.Certificate.SharedKeys.v25128, maskMove34), (EN.Certificate.SharedKeys.v24546, maskMove35), (EN.Certificate.SharedKeys.v25160, maskMove36), (EN.Certificate.SharedKeys.v27401, maskMove37), (EN.Certificate.SharedKeys.v28260, maskMove38), (EN.Certificate.SharedKeys.v27514, maskMove39), (EN.Certificate.SharedKeys.v28317, maskMove40), (EN.Certificate.SharedKeys.v27412, maskMove41), (EN.Certificate.SharedKeys.v28267, maskMove42), (EN.Certificate.SharedKeys.v27529, maskMove43), (EN.Certificate.SharedKeys.v28334, maskMove44), (EN.Certificate.SharedKeys.v31294, maskMove45), (EN.Certificate.SharedKeys.v31328, maskMove46), (EN.Certificate.SharedKeys.v31630, maskMove47), (EN.Certificate.SharedKeys.v31671, maskMove48), (EN.Certificate.SharedKeys.v23495, maskMove17), (EN.Certificate.SharedKeys.v32047, maskMove18), (EN.Certificate.SharedKeys.v32076, maskMove19), (EN.Certificate.SharedKeys.v32118, maskMove20), (EN.Certificate.SharedKeys.v32149, maskMove21), (EN.Certificate.SharedKeys.v32196, maskMove22), (EN.Certificate.SharedKeys.v32251, maskMove23), (EN.Certificate.SharedKeys.v32317, maskMove24), (EN.Certificate.SharedKeys.v32150, maskMove25), (EN.Certificate.SharedKeys.v32197, maskMove26), (EN.Certificate.SharedKeys.v32252, maskMove27), (EN.Certificate.SharedKeys.v32318, maskMove28), (EN.Certificate.SharedKeys.v32360, maskMove29), (EN.Certificate.SharedKeys.v32408, maskMove30), (EN.Certificate.SharedKeys.v32456, maskMove31), (EN.Certificate.SharedKeys.v32514, maskMove32)]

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
  replayPatternAt 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (3216303) 33554432, #[(⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06017, maskMove0), (EN.Certificate.SharedKeys.v16518, maskMove49), (EN.Certificate.SharedKeys.v17286, maskMove50), (EN.Certificate.SharedKeys.v18623, maskMove51), (EN.Certificate.SharedKeys.v19526, maskMove52), (EN.Certificate.SharedKeys.v18623, maskMove53), (EN.Certificate.SharedKeys.v19526, maskMove54), (EN.Certificate.SharedKeys.v22900, maskMove55), (EN.Certificate.SharedKeys.v23259, maskMove56), (EN.Certificate.SharedKeys.v22064, maskMove2), (EN.Certificate.SharedKeys.v24278, maskMove4), (EN.Certificate.SharedKeys.v25849, maskMove6), (EN.Certificate.SharedKeys.v26740, maskMove8), (EN.Certificate.SharedKeys.v25849, maskMove10), (EN.Certificate.SharedKeys.v26740, maskMove12), (EN.Certificate.SharedKeys.v30436, maskMove14), (EN.Certificate.SharedKeys.v30913, maskMove16), (EN.Certificate.SharedKeys.v25129, maskMove34), (EN.Certificate.SharedKeys.v25173, maskMove36), (EN.Certificate.SharedKeys.v28268, maskMove57), (EN.Certificate.SharedKeys.v28341, maskMove40), (EN.Certificate.SharedKeys.v28268, maskMove42), (EN.Certificate.SharedKeys.v28341, maskMove44), (EN.Certificate.SharedKeys.v31329, maskMove46), (EN.Certificate.SharedKeys.v31672, maskMove48), (EN.Certificate.SharedKeys.v32048, maskMove18), (EN.Certificate.SharedKeys.v32119, maskMove20), (EN.Certificate.SharedKeys.v32198, maskMove22), (EN.Certificate.SharedKeys.v32319, maskMove24), (EN.Certificate.SharedKeys.v32198, maskMove26), (EN.Certificate.SharedKeys.v32319, maskMove28), (EN.Certificate.SharedKeys.v32409, maskMove30), (EN.Certificate.SharedKeys.v32515, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2741669) 67108864, #[(⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06016, maskMove0), (EN.Certificate.SharedKeys.v16732, maskMove58), (EN.Certificate.SharedKeys.v17286, maskMove50), (EN.Certificate.SharedKeys.v19389, maskMove59), (EN.Certificate.SharedKeys.v19526, maskMove52), (EN.Certificate.SharedKeys.v19389, maskMove60), (EN.Certificate.SharedKeys.v19526, maskMove54), (EN.Certificate.SharedKeys.v23206, maskMove61), (EN.Certificate.SharedKeys.v23259, maskMove56), (EN.Certificate.SharedKeys.v24154, maskMove3), (EN.Certificate.SharedKeys.v24278, maskMove4), (EN.Certificate.SharedKeys.v26509, maskMove7), (EN.Certificate.SharedKeys.v26740, maskMove8), (EN.Certificate.SharedKeys.v26509, maskMove11), (EN.Certificate.SharedKeys.v26740, maskMove12), (EN.Certificate.SharedKeys.v30874, maskMove15), (EN.Certificate.SharedKeys.v30913, maskMove16), (EN.Certificate.SharedKeys.v24551, maskMove62), (EN.Certificate.SharedKeys.v25173, maskMove36), (EN.Certificate.SharedKeys.v27535, maskMove39), (EN.Certificate.SharedKeys.v28341, maskMove40), (EN.Certificate.SharedKeys.v27535, maskMove43), (EN.Certificate.SharedKeys.v28341, maskMove44), (EN.Certificate.SharedKeys.v31631, maskMove47), (EN.Certificate.SharedKeys.v31672, maskMove48), (EN.Certificate.SharedKeys.v32061, maskMove63), (EN.Certificate.SharedKeys.v32119, maskMove20), (EN.Certificate.SharedKeys.v32253, maskMove23), (EN.Certificate.SharedKeys.v32319, maskMove24), (EN.Certificate.SharedKeys.v32253, maskMove27), (EN.Certificate.SharedKeys.v32319, maskMove28), (EN.Certificate.SharedKeys.v32457, maskMove31), (EN.Certificate.SharedKeys.v32515, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (537339) 67108864, #[(⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06015, maskMove64), (EN.Certificate.SharedKeys.v18014, maskMove65), (EN.Certificate.SharedKeys.v18623, maskMove51), (EN.Certificate.SharedKeys.v19389, maskMove59), (EN.Certificate.SharedKeys.v19526, maskMove52), (EN.Certificate.SharedKeys.v22662, maskMove66), (EN.Certificate.SharedKeys.v22900, maskMove55), (EN.Certificate.SharedKeys.v23206, maskMove61), (EN.Certificate.SharedKeys.v23259, maskMove56), (EN.Certificate.SharedKeys.v24703, maskMove5), (EN.Certificate.SharedKeys.v25849, maskMove6), (EN.Certificate.SharedKeys.v26509, maskMove7), (EN.Certificate.SharedKeys.v26740, maskMove8), (EN.Certificate.SharedKeys.v30404, maskMove13), (EN.Certificate.SharedKeys.v30436, maskMove14), (EN.Certificate.SharedKeys.v30874, maskMove15), (EN.Certificate.SharedKeys.v30913, maskMove16), (EN.Certificate.SharedKeys.v27407, maskMove37), (EN.Certificate.SharedKeys.v28268, maskMove57), (EN.Certificate.SharedKeys.v27535, maskMove39), (EN.Certificate.SharedKeys.v28341, maskMove40), (EN.Certificate.SharedKeys.v31295, maskMove45), (EN.Certificate.SharedKeys.v31329, maskMove46), (EN.Certificate.SharedKeys.v31631, maskMove47), (EN.Certificate.SharedKeys.v31672, maskMove48), (EN.Certificate.SharedKeys.v32132, maskMove67), (EN.Certificate.SharedKeys.v32198, maskMove22), (EN.Certificate.SharedKeys.v32253, maskMove23), (EN.Certificate.SharedKeys.v32319, maskMove24), (EN.Certificate.SharedKeys.v32361, maskMove29), (EN.Certificate.SharedKeys.v32409, maskMove30), (EN.Certificate.SharedKeys.v32457, maskMove31), (EN.Certificate.SharedKeys.v32515, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (537339) 67108864, #[(⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-274361) 33554432, #[(⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06014, maskMove0), (EN.Certificate.SharedKeys.v21629, maskMove1), (EN.Certificate.SharedKeys.v22064, maskMove2), (EN.Certificate.SharedKeys.v24154, maskMove3), (EN.Certificate.SharedKeys.v24278, maskMove4), (EN.Certificate.SharedKeys.v24703, maskMove5), (EN.Certificate.SharedKeys.v25849, maskMove6), (EN.Certificate.SharedKeys.v26509, maskMove7), (EN.Certificate.SharedKeys.v26740, maskMove8), (EN.Certificate.SharedKeys.v24703, maskMove9), (EN.Certificate.SharedKeys.v25849, maskMove10), (EN.Certificate.SharedKeys.v26509, maskMove11), (EN.Certificate.SharedKeys.v26740, maskMove12), (EN.Certificate.SharedKeys.v30404, maskMove13), (EN.Certificate.SharedKeys.v30436, maskMove14), (EN.Certificate.SharedKeys.v30874, maskMove15), (EN.Certificate.SharedKeys.v30913, maskMove16), (EN.Certificate.SharedKeys.v23484, maskMove17), (EN.Certificate.SharedKeys.v32048, maskMove18), (EN.Certificate.SharedKeys.v32061, maskMove63), (EN.Certificate.SharedKeys.v32119, maskMove20), (EN.Certificate.SharedKeys.v32132, maskMove67), (EN.Certificate.SharedKeys.v32198, maskMove22), (EN.Certificate.SharedKeys.v32253, maskMove23), (EN.Certificate.SharedKeys.v32319, maskMove24), (EN.Certificate.SharedKeys.v32132, maskMove68), (EN.Certificate.SharedKeys.v32198, maskMove26), (EN.Certificate.SharedKeys.v32253, maskMove27), (EN.Certificate.SharedKeys.v32319, maskMove28), (EN.Certificate.SharedKeys.v32361, maskMove29), (EN.Certificate.SharedKeys.v32409, maskMove30), (EN.Certificate.SharedKeys.v32457, maskMove31), (EN.Certificate.SharedKeys.v32515, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-825749) 8388608, #[(⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06013, maskMove0), (EN.Certificate.SharedKeys.v22030, maskMove33), (EN.Certificate.SharedKeys.v25129, maskMove34), (EN.Certificate.SharedKeys.v24551, maskMove62), (EN.Certificate.SharedKeys.v25173, maskMove36), (EN.Certificate.SharedKeys.v27407, maskMove37), (EN.Certificate.SharedKeys.v28268, maskMove57), (EN.Certificate.SharedKeys.v27535, maskMove39), (EN.Certificate.SharedKeys.v28341, maskMove40), (EN.Certificate.SharedKeys.v27407, maskMove41), (EN.Certificate.SharedKeys.v28268, maskMove42), (EN.Certificate.SharedKeys.v27535, maskMove43), (EN.Certificate.SharedKeys.v28341, maskMove44), (EN.Certificate.SharedKeys.v31295, maskMove45), (EN.Certificate.SharedKeys.v31329, maskMove46), (EN.Certificate.SharedKeys.v31631, maskMove47), (EN.Certificate.SharedKeys.v31672, maskMove48), (EN.Certificate.SharedKeys.v23484, maskMove17), (EN.Certificate.SharedKeys.v32048, maskMove18), (EN.Certificate.SharedKeys.v32061, maskMove63), (EN.Certificate.SharedKeys.v32119, maskMove20), (EN.Certificate.SharedKeys.v32132, maskMove67), (EN.Certificate.SharedKeys.v32198, maskMove22), (EN.Certificate.SharedKeys.v32253, maskMove23), (EN.Certificate.SharedKeys.v32319, maskMove24), (EN.Certificate.SharedKeys.v32132, maskMove68), (EN.Certificate.SharedKeys.v32198, maskMove26), (EN.Certificate.SharedKeys.v32253, maskMove27), (EN.Certificate.SharedKeys.v32319, maskMove28), (EN.Certificate.SharedKeys.v32361, maskMove29), (EN.Certificate.SharedKeys.v32409, maskMove30), (EN.Certificate.SharedKeys.v32457, maskMove31), (EN.Certificate.SharedKeys.v32515, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-577499) 16777216, #[(⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06023, maskMove0), (EN.Certificate.SharedKeys.v16519, maskMove49), (EN.Certificate.SharedKeys.v17287, maskMove50), (EN.Certificate.SharedKeys.v18622, maskMove69), (EN.Certificate.SharedKeys.v19528, maskMove52), (EN.Certificate.SharedKeys.v18622, maskMove70), (EN.Certificate.SharedKeys.v19528, maskMove54), (EN.Certificate.SharedKeys.v22901, maskMove55), (EN.Certificate.SharedKeys.v23261, maskMove56), (EN.Certificate.SharedKeys.v22067, maskMove2), (EN.Certificate.SharedKeys.v24279, maskMove4), (EN.Certificate.SharedKeys.v25850, maskMove71), (EN.Certificate.SharedKeys.v26743, maskMove8), (EN.Certificate.SharedKeys.v25850, maskMove72), (EN.Certificate.SharedKeys.v26743, maskMove12), (EN.Certificate.SharedKeys.v30437, maskMove14), (EN.Certificate.SharedKeys.v30914, maskMove16), (EN.Certificate.SharedKeys.v25131, maskMove34), (EN.Certificate.SharedKeys.v25184, maskMove36), (EN.Certificate.SharedKeys.v28271, maskMove57), (EN.Certificate.SharedKeys.v28355, maskMove40), (EN.Certificate.SharedKeys.v28271, maskMove42), (EN.Certificate.SharedKeys.v28355, maskMove44), (EN.Certificate.SharedKeys.v31330, maskMove46), (EN.Certificate.SharedKeys.v31673, maskMove48), (EN.Certificate.SharedKeys.v32049, maskMove18), (EN.Certificate.SharedKeys.v32120, maskMove20), (EN.Certificate.SharedKeys.v32199, maskMove22), (EN.Certificate.SharedKeys.v32320, maskMove24), (EN.Certificate.SharedKeys.v32199, maskMove26), (EN.Certificate.SharedKeys.v32320, maskMove28), (EN.Certificate.SharedKeys.v32410, maskMove30), (EN.Certificate.SharedKeys.v32516, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (393971) 33554432, #[(⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06022, maskMove0), (EN.Certificate.SharedKeys.v16742, maskMove58), (EN.Certificate.SharedKeys.v17287, maskMove50), (EN.Certificate.SharedKeys.v19390, maskMove59), (EN.Certificate.SharedKeys.v19528, maskMove52), (EN.Certificate.SharedKeys.v19390, maskMove60), (EN.Certificate.SharedKeys.v19528, maskMove54), (EN.Certificate.SharedKeys.v23207, maskMove61), (EN.Certificate.SharedKeys.v23261, maskMove56), (EN.Certificate.SharedKeys.v24158, maskMove3), (EN.Certificate.SharedKeys.v24279, maskMove4), (EN.Certificate.SharedKeys.v26512, maskMove7), (EN.Certificate.SharedKeys.v26743, maskMove8), (EN.Certificate.SharedKeys.v26512, maskMove11), (EN.Certificate.SharedKeys.v26743, maskMove12), (EN.Certificate.SharedKeys.v30875, maskMove15), (EN.Certificate.SharedKeys.v30914, maskMove16), (EN.Certificate.SharedKeys.v24557, maskMove35), (EN.Certificate.SharedKeys.v25184, maskMove36), (EN.Certificate.SharedKeys.v27543, maskMove39), (EN.Certificate.SharedKeys.v28355, maskMove40), (EN.Certificate.SharedKeys.v27543, maskMove43), (EN.Certificate.SharedKeys.v28355, maskMove44), (EN.Certificate.SharedKeys.v31634, maskMove47), (EN.Certificate.SharedKeys.v31673, maskMove48), (EN.Certificate.SharedKeys.v32077, maskMove19), (EN.Certificate.SharedKeys.v32120, maskMove20), (EN.Certificate.SharedKeys.v32254, maskMove23), (EN.Certificate.SharedKeys.v32320, maskMove24), (EN.Certificate.SharedKeys.v32254, maskMove27), (EN.Certificate.SharedKeys.v32320, maskMove28), (EN.Certificate.SharedKeys.v32458, maskMove31), (EN.Certificate.SharedKeys.v32516, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-820341) 33554432, #[(⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06021, maskMove64), (EN.Certificate.SharedKeys.v18001, maskMove65), (EN.Certificate.SharedKeys.v18622, maskMove69), (EN.Certificate.SharedKeys.v19390, maskMove59), (EN.Certificate.SharedKeys.v19528, maskMove52), (EN.Certificate.SharedKeys.v22663, maskMove66), (EN.Certificate.SharedKeys.v22901, maskMove55), (EN.Certificate.SharedKeys.v23207, maskMove61), (EN.Certificate.SharedKeys.v23261, maskMove56), (EN.Certificate.SharedKeys.v24688, maskMove5), (EN.Certificate.SharedKeys.v25850, maskMove71), (EN.Certificate.SharedKeys.v26512, maskMove7), (EN.Certificate.SharedKeys.v26743, maskMove8), (EN.Certificate.SharedKeys.v30405, maskMove13), (EN.Certificate.SharedKeys.v30437, maskMove14), (EN.Certificate.SharedKeys.v30875, maskMove15), (EN.Certificate.SharedKeys.v30914, maskMove16), (EN.Certificate.SharedKeys.v27412, maskMove73), (EN.Certificate.SharedKeys.v28271, maskMove57), (EN.Certificate.SharedKeys.v27543, maskMove39), (EN.Certificate.SharedKeys.v28355, maskMove40), (EN.Certificate.SharedKeys.v31298, maskMove45), (EN.Certificate.SharedKeys.v31330, maskMove46), (EN.Certificate.SharedKeys.v31634, maskMove47), (EN.Certificate.SharedKeys.v31673, maskMove48), (EN.Certificate.SharedKeys.v32150, maskMove67), (EN.Certificate.SharedKeys.v32199, maskMove22), (EN.Certificate.SharedKeys.v32254, maskMove23), (EN.Certificate.SharedKeys.v32320, maskMove24), (EN.Certificate.SharedKeys.v32362, maskMove29), (EN.Certificate.SharedKeys.v32410, maskMove30), (EN.Certificate.SharedKeys.v32458, maskMove31), (EN.Certificate.SharedKeys.v32516, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-820341) 33554432, #[(⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-7179) 8388608, #[(⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06020, maskMove0), (EN.Certificate.SharedKeys.v21638, maskMove1), (EN.Certificate.SharedKeys.v22067, maskMove2), (EN.Certificate.SharedKeys.v24158, maskMove3), (EN.Certificate.SharedKeys.v24279, maskMove4), (EN.Certificate.SharedKeys.v24688, maskMove5), (EN.Certificate.SharedKeys.v25850, maskMove71), (EN.Certificate.SharedKeys.v26512, maskMove7), (EN.Certificate.SharedKeys.v26743, maskMove8), (EN.Certificate.SharedKeys.v24688, maskMove9), (EN.Certificate.SharedKeys.v25850, maskMove72), (EN.Certificate.SharedKeys.v26512, maskMove11), (EN.Certificate.SharedKeys.v26743, maskMove12), (EN.Certificate.SharedKeys.v30405, maskMove13), (EN.Certificate.SharedKeys.v30437, maskMove14), (EN.Certificate.SharedKeys.v30875, maskMove15), (EN.Certificate.SharedKeys.v30914, maskMove16), (EN.Certificate.SharedKeys.v23496, maskMove17), (EN.Certificate.SharedKeys.v32049, maskMove18), (EN.Certificate.SharedKeys.v32077, maskMove19), (EN.Certificate.SharedKeys.v32120, maskMove20), (EN.Certificate.SharedKeys.v32150, maskMove67), (EN.Certificate.SharedKeys.v32199, maskMove22), (EN.Certificate.SharedKeys.v32254, maskMove23), (EN.Certificate.SharedKeys.v32320, maskMove24), (EN.Certificate.SharedKeys.v32150, maskMove68), (EN.Certificate.SharedKeys.v32199, maskMove26), (EN.Certificate.SharedKeys.v32254, maskMove27), (EN.Certificate.SharedKeys.v32320, maskMove28), (EN.Certificate.SharedKeys.v32362, maskMove29), (EN.Certificate.SharedKeys.v32410, maskMove30), (EN.Certificate.SharedKeys.v32458, maskMove31), (EN.Certificate.SharedKeys.v32516, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-62205) 16777216, #[(⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06019, maskMove0), (EN.Certificate.SharedKeys.v22033, maskMove33), (EN.Certificate.SharedKeys.v25131, maskMove34), (EN.Certificate.SharedKeys.v24557, maskMove35), (EN.Certificate.SharedKeys.v25184, maskMove36), (EN.Certificate.SharedKeys.v27412, maskMove73), (EN.Certificate.SharedKeys.v28271, maskMove57), (EN.Certificate.SharedKeys.v27543, maskMove39), (EN.Certificate.SharedKeys.v28355, maskMove40), (EN.Certificate.SharedKeys.v27412, maskMove74), (EN.Certificate.SharedKeys.v28271, maskMove42), (EN.Certificate.SharedKeys.v27543, maskMove43), (EN.Certificate.SharedKeys.v28355, maskMove44), (EN.Certificate.SharedKeys.v31298, maskMove45), (EN.Certificate.SharedKeys.v31330, maskMove46), (EN.Certificate.SharedKeys.v31634, maskMove47), (EN.Certificate.SharedKeys.v31673, maskMove48), (EN.Certificate.SharedKeys.v23496, maskMove17), (EN.Certificate.SharedKeys.v32049, maskMove18), (EN.Certificate.SharedKeys.v32077, maskMove19), (EN.Certificate.SharedKeys.v32120, maskMove20), (EN.Certificate.SharedKeys.v32150, maskMove67), (EN.Certificate.SharedKeys.v32199, maskMove22), (EN.Certificate.SharedKeys.v32254, maskMove23), (EN.Certificate.SharedKeys.v32320, maskMove24), (EN.Certificate.SharedKeys.v32150, maskMove68), (EN.Certificate.SharedKeys.v32199, maskMove26), (EN.Certificate.SharedKeys.v32254, maskMove27), (EN.Certificate.SharedKeys.v32320, maskMove28), (EN.Certificate.SharedKeys.v32362, maskMove29), (EN.Certificate.SharedKeys.v32410, maskMove30), (EN.Certificate.SharedKeys.v32458, maskMove31), (EN.Certificate.SharedKeys.v32516, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-8362567) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00078, maskMove75), (EN.Certificate.SharedKeys.v00289, maskMove76), (EN.Certificate.SharedKeys.v00530, maskMove77), (EN.Certificate.SharedKeys.v00595, maskMove78), (EN.Certificate.SharedKeys.v00683, maskMove79)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4861317) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00084, maskMove75), (EN.Certificate.SharedKeys.v00279, maskMove80), (EN.Certificate.SharedKeys.v00530, maskMove77), (EN.Certificate.SharedKeys.v00579, maskMove81), (EN.Certificate.SharedKeys.v00683, maskMove79)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06704
end
