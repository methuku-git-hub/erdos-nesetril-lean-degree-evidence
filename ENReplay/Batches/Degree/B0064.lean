module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import ENReplay.Keys.P017
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04096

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
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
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
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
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
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-192175) 8388608, #[(⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01893, maskMove0), (EN.Certificate.SharedKeys.v06061, maskMove1), (EN.Certificate.SharedKeys.v12326, maskMove2), (EN.Certificate.SharedKeys.v07274, maskMove3), (EN.Certificate.SharedKeys.v12388, maskMove4), (EN.Certificate.SharedKeys.v09559, maskMove5), (EN.Certificate.SharedKeys.v12565, maskMove6), (EN.Certificate.SharedKeys.v09931, maskMove7), (EN.Certificate.SharedKeys.v12695, maskMove8), (EN.Certificate.SharedKeys.v09559, maskMove9), (EN.Certificate.SharedKeys.v12565, maskMove10), (EN.Certificate.SharedKeys.v09931, maskMove11), (EN.Certificate.SharedKeys.v12695, maskMove12), (EN.Certificate.SharedKeys.v12817, maskMove13), (EN.Certificate.SharedKeys.v12982, maskMove14), (EN.Certificate.SharedKeys.v13126, maskMove15), (EN.Certificate.SharedKeys.v13341, maskMove16)]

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
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-48155) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00982, maskMove17), (EN.Certificate.SharedKeys.v03866, maskMove18), (EN.Certificate.SharedKeys.v04193, maskMove19), (EN.Certificate.SharedKeys.v04193, maskMove20), (EN.Certificate.SharedKeys.v04680, maskMove21), (EN.Certificate.SharedKeys.v04884, maskMove22), (EN.Certificate.SharedKeys.v05769, maskMove23), (EN.Certificate.SharedKeys.v05769, maskMove24), (EN.Certificate.SharedKeys.v06937, maskMove25), (EN.Certificate.SharedKeys.v04891, maskMove26), (EN.Certificate.SharedKeys.v05791, maskMove27), (EN.Certificate.SharedKeys.v05791, maskMove28), (EN.Certificate.SharedKeys.v06961, maskMove29), (EN.Certificate.SharedKeys.v07381, maskMove30), (EN.Certificate.SharedKeys.v08017, maskMove31), (EN.Certificate.SharedKeys.v08017, maskMove32), (EN.Certificate.SharedKeys.v08219, maskMove33)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-570049) 16777216, #[(⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 663, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00974, maskMove17), (EN.Certificate.SharedKeys.v04780, maskMove34), (EN.Certificate.SharedKeys.v04884, maskMove22), (EN.Certificate.SharedKeys.v05570, maskMove35), (EN.Certificate.SharedKeys.v05769, maskMove23), (EN.Certificate.SharedKeys.v05570, maskMove36), (EN.Certificate.SharedKeys.v05769, maskMove24), (EN.Certificate.SharedKeys.v06737, maskMove37), (EN.Certificate.SharedKeys.v06937, maskMove25), (EN.Certificate.SharedKeys.v07271, maskMove38), (EN.Certificate.SharedKeys.v07381, maskMove30), (EN.Certificate.SharedKeys.v07817, maskMove39), (EN.Certificate.SharedKeys.v08017, maskMove31), (EN.Certificate.SharedKeys.v07817, maskMove40), (EN.Certificate.SharedKeys.v08017, maskMove32), (EN.Certificate.SharedKeys.v08129, maskMove41), (EN.Certificate.SharedKeys.v08219, maskMove33)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (126165) 8388608, #[(⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00977, maskMove42), (EN.Certificate.SharedKeys.v04038, maskMove43), (EN.Certificate.SharedKeys.v04193, maskMove19), (EN.Certificate.SharedKeys.v04609, maskMove44), (EN.Certificate.SharedKeys.v04680, maskMove21), (EN.Certificate.SharedKeys.v05570, maskMove35), (EN.Certificate.SharedKeys.v05769, maskMove23), (EN.Certificate.SharedKeys.v06737, maskMove37), (EN.Certificate.SharedKeys.v06937, maskMove25), (EN.Certificate.SharedKeys.v05631, maskMove45), (EN.Certificate.SharedKeys.v05791, maskMove27), (EN.Certificate.SharedKeys.v06761, maskMove46), (EN.Certificate.SharedKeys.v06961, maskMove29), (EN.Certificate.SharedKeys.v07817, maskMove39), (EN.Certificate.SharedKeys.v08017, maskMove31), (EN.Certificate.SharedKeys.v08129, maskMove41), (EN.Certificate.SharedKeys.v08219, maskMove33)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (126165) 8388608, #[(⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-632703) 16777216, #[(⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00973, maskMove17), (EN.Certificate.SharedKeys.v04829, maskMove47), (EN.Certificate.SharedKeys.v04891, maskMove26), (EN.Certificate.SharedKeys.v05631, maskMove45), (EN.Certificate.SharedKeys.v05791, maskMove27), (EN.Certificate.SharedKeys.v05631, maskMove48), (EN.Certificate.SharedKeys.v05791, maskMove28), (EN.Certificate.SharedKeys.v06761, maskMove46), (EN.Certificate.SharedKeys.v06961, maskMove29), (EN.Certificate.SharedKeys.v07271, maskMove38), (EN.Certificate.SharedKeys.v07381, maskMove30), (EN.Certificate.SharedKeys.v07817, maskMove39), (EN.Certificate.SharedKeys.v08017, maskMove31), (EN.Certificate.SharedKeys.v07817, maskMove40), (EN.Certificate.SharedKeys.v08017, maskMove32), (EN.Certificate.SharedKeys.v08129, maskMove41), (EN.Certificate.SharedKeys.v08219, maskMove33)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (175495) 16777216, #[(⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04781, maskMove49), (EN.Certificate.SharedKeys.v16190, maskMove50), (EN.Certificate.SharedKeys.v16750, maskMove51), (EN.Certificate.SharedKeys.v16800, maskMove52), (EN.Certificate.SharedKeys.v18163, maskMove53), (EN.Certificate.SharedKeys.v16800, maskMove54), (EN.Certificate.SharedKeys.v18163, maskMove55), (EN.Certificate.SharedKeys.v21671, maskMove56), (EN.Certificate.SharedKeys.v21996, maskMove57), (EN.Certificate.SharedKeys.v16826, maskMove58), (EN.Certificate.SharedKeys.v21718, maskMove59), (EN.Certificate.SharedKeys.v18319, maskMove60), (EN.Certificate.SharedKeys.v22294, maskMove61), (EN.Certificate.SharedKeys.v18319, maskMove62), (EN.Certificate.SharedKeys.v22294, maskMove63), (EN.Certificate.SharedKeys.v22418, maskMove64), (EN.Certificate.SharedKeys.v24380, maskMove65), (EN.Certificate.SharedKeys.v24135, maskMove66), (EN.Certificate.SharedKeys.v24182, maskMove67), (EN.Certificate.SharedKeys.v24528, maskMove68), (EN.Certificate.SharedKeys.v24819, maskMove69), (EN.Certificate.SharedKeys.v24528, maskMove70), (EN.Certificate.SharedKeys.v24819, maskMove71), (EN.Certificate.SharedKeys.v25100, maskMove72), (EN.Certificate.SharedKeys.v25346, maskMove73), (EN.Certificate.SharedKeys.v24583, maskMove74), (EN.Certificate.SharedKeys.v25215, maskMove75), (EN.Certificate.SharedKeys.v24956, maskMove76), (EN.Certificate.SharedKeys.v25414, maskMove77), (EN.Certificate.SharedKeys.v24956, maskMove78), (EN.Certificate.SharedKeys.v25414, maskMove79), (EN.Certificate.SharedKeys.v25472, maskMove80), (EN.Certificate.SharedKeys.v25574, maskMove81)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-125543) 16777216, #[(⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04780, maskMove49), (EN.Certificate.SharedKeys.v16402, maskMove82), (EN.Certificate.SharedKeys.v16750, maskMove51), (EN.Certificate.SharedKeys.v18026, maskMove83), (EN.Certificate.SharedKeys.v18163, maskMove53), (EN.Certificate.SharedKeys.v18026, maskMove84), (EN.Certificate.SharedKeys.v18163, maskMove55), (EN.Certificate.SharedKeys.v21933, maskMove85), (EN.Certificate.SharedKeys.v21996, maskMove57), (EN.Certificate.SharedKeys.v21694, maskMove86), (EN.Certificate.SharedKeys.v21718, maskMove59), (EN.Certificate.SharedKeys.v22194, maskMove87), (EN.Certificate.SharedKeys.v22294, maskMove61), (EN.Certificate.SharedKeys.v22194, maskMove88), (EN.Certificate.SharedKeys.v22294, maskMove63), (EN.Certificate.SharedKeys.v24332, maskMove89), (EN.Certificate.SharedKeys.v24380, maskMove65), (EN.Certificate.SharedKeys.v22085, maskMove90), (EN.Certificate.SharedKeys.v24182, maskMove67), (EN.Certificate.SharedKeys.v24764, maskMove91), (EN.Certificate.SharedKeys.v24819, maskMove69), (EN.Certificate.SharedKeys.v24764, maskMove92), (EN.Certificate.SharedKeys.v24819, maskMove71), (EN.Certificate.SharedKeys.v25317, maskMove93), (EN.Certificate.SharedKeys.v25346, maskMove73), (EN.Certificate.SharedKeys.v25169, maskMove94), (EN.Certificate.SharedKeys.v25215, maskMove75), (EN.Certificate.SharedKeys.v25378, maskMove95), (EN.Certificate.SharedKeys.v25414, maskMove77), (EN.Certificate.SharedKeys.v25378, maskMove96), (EN.Certificate.SharedKeys.v25414, maskMove79), (EN.Certificate.SharedKeys.v25516, maskMove97), (EN.Certificate.SharedKeys.v25574, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-340333) 33554432, #[(⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04779, maskMove98), (EN.Certificate.SharedKeys.v16704, maskMove99), (EN.Certificate.SharedKeys.v16800, maskMove52), (EN.Certificate.SharedKeys.v18026, maskMove83), (EN.Certificate.SharedKeys.v18163, maskMove53), (EN.Certificate.SharedKeys.v21647, maskMove100), (EN.Certificate.SharedKeys.v21671, maskMove56), (EN.Certificate.SharedKeys.v21933, maskMove85), (EN.Certificate.SharedKeys.v21996, maskMove57), (EN.Certificate.SharedKeys.v18228, maskMove101), (EN.Certificate.SharedKeys.v18319, maskMove60), (EN.Certificate.SharedKeys.v22194, maskMove87), (EN.Certificate.SharedKeys.v22294, maskMove61), (EN.Certificate.SharedKeys.v22340, maskMove102), (EN.Certificate.SharedKeys.v22418, maskMove64), (EN.Certificate.SharedKeys.v24332, maskMove89), (EN.Certificate.SharedKeys.v24380, maskMove65), (EN.Certificate.SharedKeys.v24492, maskMove103), (EN.Certificate.SharedKeys.v24528, maskMove68), (EN.Certificate.SharedKeys.v24764, maskMove91), (EN.Certificate.SharedKeys.v24819, maskMove69), (EN.Certificate.SharedKeys.v25061, maskMove104), (EN.Certificate.SharedKeys.v25100, maskMove72), (EN.Certificate.SharedKeys.v25317, maskMove93), (EN.Certificate.SharedKeys.v25346, maskMove73), (EN.Certificate.SharedKeys.v24901, maskMove105), (EN.Certificate.SharedKeys.v24956, maskMove76), (EN.Certificate.SharedKeys.v25378, maskMove95), (EN.Certificate.SharedKeys.v25414, maskMove77), (EN.Certificate.SharedKeys.v25443, maskMove106), (EN.Certificate.SharedKeys.v25472, maskMove80), (EN.Certificate.SharedKeys.v25516, maskMove97), (EN.Certificate.SharedKeys.v25574, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-340333) 33554432, #[(⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-123649) 16777216, #[(⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04778, maskMove49), (EN.Certificate.SharedKeys.v16733, maskMove107), (EN.Certificate.SharedKeys.v16826, maskMove58), (EN.Certificate.SharedKeys.v21694, maskMove86), (EN.Certificate.SharedKeys.v21718, maskMove59), (EN.Certificate.SharedKeys.v18228, maskMove101), (EN.Certificate.SharedKeys.v18319, maskMove60), (EN.Certificate.SharedKeys.v22194, maskMove87), (EN.Certificate.SharedKeys.v22294, maskMove61), (EN.Certificate.SharedKeys.v18228, maskMove108), (EN.Certificate.SharedKeys.v18319, maskMove62), (EN.Certificate.SharedKeys.v22194, maskMove88), (EN.Certificate.SharedKeys.v22294, maskMove63), (EN.Certificate.SharedKeys.v22340, maskMove102), (EN.Certificate.SharedKeys.v22418, maskMove64), (EN.Certificate.SharedKeys.v24332, maskMove89), (EN.Certificate.SharedKeys.v24380, maskMove65), (EN.Certificate.SharedKeys.v24554, maskMove109), (EN.Certificate.SharedKeys.v24583, maskMove74), (EN.Certificate.SharedKeys.v25169, maskMove94), (EN.Certificate.SharedKeys.v25215, maskMove75), (EN.Certificate.SharedKeys.v24901, maskMove105), (EN.Certificate.SharedKeys.v24956, maskMove76), (EN.Certificate.SharedKeys.v25378, maskMove95), (EN.Certificate.SharedKeys.v25414, maskMove77), (EN.Certificate.SharedKeys.v24901, maskMove110), (EN.Certificate.SharedKeys.v24956, maskMove78), (EN.Certificate.SharedKeys.v25378, maskMove96), (EN.Certificate.SharedKeys.v25414, maskMove79), (EN.Certificate.SharedKeys.v25443, maskMove106), (EN.Certificate.SharedKeys.v25472, maskMove80), (EN.Certificate.SharedKeys.v25516, maskMove97), (EN.Certificate.SharedKeys.v25574, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (406799) 67108864, #[(⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04777, maskMove49), (EN.Certificate.SharedKeys.v21757, maskMove111), (EN.Certificate.SharedKeys.v24135, maskMove66), (EN.Certificate.SharedKeys.v22085, maskMove90), (EN.Certificate.SharedKeys.v24182, maskMove67), (EN.Certificate.SharedKeys.v24492, maskMove103), (EN.Certificate.SharedKeys.v24528, maskMove68), (EN.Certificate.SharedKeys.v24764, maskMove91), (EN.Certificate.SharedKeys.v24819, maskMove69), (EN.Certificate.SharedKeys.v24492, maskMove112), (EN.Certificate.SharedKeys.v24528, maskMove70), (EN.Certificate.SharedKeys.v24764, maskMove92), (EN.Certificate.SharedKeys.v24819, maskMove71), (EN.Certificate.SharedKeys.v25061, maskMove104), (EN.Certificate.SharedKeys.v25100, maskMove72), (EN.Certificate.SharedKeys.v25317, maskMove93), (EN.Certificate.SharedKeys.v25346, maskMove73), (EN.Certificate.SharedKeys.v24554, maskMove109), (EN.Certificate.SharedKeys.v24583, maskMove74), (EN.Certificate.SharedKeys.v25169, maskMove94), (EN.Certificate.SharedKeys.v25215, maskMove75), (EN.Certificate.SharedKeys.v24901, maskMove105), (EN.Certificate.SharedKeys.v24956, maskMove76), (EN.Certificate.SharedKeys.v25378, maskMove95), (EN.Certificate.SharedKeys.v25414, maskMove77), (EN.Certificate.SharedKeys.v24901, maskMove110), (EN.Certificate.SharedKeys.v24956, maskMove78), (EN.Certificate.SharedKeys.v25378, maskMove96), (EN.Certificate.SharedKeys.v25414, maskMove79), (EN.Certificate.SharedKeys.v25443, maskMove106), (EN.Certificate.SharedKeys.v25472, maskMove80), (EN.Certificate.SharedKeys.v25516, maskMove97), (EN.Certificate.SharedKeys.v25574, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1521411) 33554432, #[(⟨3, 7, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00081, maskMove113), (EN.Certificate.SharedKeys.v00299, maskMove114), (EN.Certificate.SharedKeys.v00534, maskMove115), (EN.Certificate.SharedKeys.v00605, maskMove116), (EN.Certificate.SharedKeys.v00687, maskMove117)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1966985) 67108864, #[(⟨3, 7, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00087, maskMove113), (EN.Certificate.SharedKeys.v00285, maskMove118), (EN.Certificate.SharedKeys.v00534, maskMove115), (EN.Certificate.SharedKeys.v00582, maskMove119), (EN.Certificate.SharedKeys.v00687, maskMove117)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-339331) 8388608, #[(⟨3, 7, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00079, maskMove113), (EN.Certificate.SharedKeys.v00453, maskMove120), (EN.Certificate.SharedKeys.v00582, maskMove119), (EN.Certificate.SharedKeys.v00605, maskMove116), (EN.Certificate.SharedKeys.v00687, maskMove117)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1805095) 67108864, #[(⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00300, maskMove118), (EN.Certificate.SharedKeys.v00888, maskMove121), (EN.Certificate.SharedKeys.v01458, maskMove122), (EN.Certificate.SharedKeys.v01536, maskMove123), (EN.Certificate.SharedKeys.v02288, maskMove124), (EN.Certificate.SharedKeys.v02433, maskMove125), (EN.Certificate.SharedKeys.v02802, maskMove126), (EN.Certificate.SharedKeys.v02940, maskMove127), (EN.Certificate.SharedKeys.v03351, maskMove128)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2095
  destination := 123
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-516033) 33554432, #[(⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00291, maskMove0), (EN.Certificate.SharedKeys.v01973, maskMove1), (EN.Certificate.SharedKeys.v02433, maskMove2), (EN.Certificate.SharedKeys.v02562, maskMove3), (EN.Certificate.SharedKeys.v02802, maskMove4), (EN.Certificate.SharedKeys.v02734, maskMove5), (EN.Certificate.SharedKeys.v02940, maskMove6), (EN.Certificate.SharedKeys.v03105, maskMove7), (EN.Certificate.SharedKeys.v03351, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1826859) 67108864, #[(⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00296, maskMove0), (EN.Certificate.SharedKeys.v01116, maskMove9), (EN.Certificate.SharedKeys.v01458, maskMove10), (EN.Certificate.SharedKeys.v02044, maskMove11), (EN.Certificate.SharedKeys.v02288, maskMove12), (EN.Certificate.SharedKeys.v02562, maskMove3), (EN.Certificate.SharedKeys.v02802, maskMove4), (EN.Certificate.SharedKeys.v03105, maskMove7), (EN.Certificate.SharedKeys.v03351, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1156215) 67108864, #[(⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00293, maskMove0), (EN.Certificate.SharedKeys.v01178, maskMove13), (EN.Certificate.SharedKeys.v01536, maskMove14), (EN.Certificate.SharedKeys.v02044, maskMove11), (EN.Certificate.SharedKeys.v02288, maskMove12), (EN.Certificate.SharedKeys.v02734, maskMove5), (EN.Certificate.SharedKeys.v02940, maskMove6), (EN.Certificate.SharedKeys.v03105, maskMove7), (EN.Certificate.SharedKeys.v03351, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1158715) 67108864, #[(⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01968, maskMove15), (EN.Certificate.SharedKeys.v04788, maskMove16), (EN.Certificate.SharedKeys.v06167, maskMove17), (EN.Certificate.SharedKeys.v07102, maskMove18), (EN.Certificate.SharedKeys.v08808, maskMove19), (EN.Certificate.SharedKeys.v07161, maskMove20), (EN.Certificate.SharedKeys.v08871, maskMove21), (EN.Certificate.SharedKeys.v11986, maskMove22), (EN.Certificate.SharedKeys.v12106, maskMove23), (EN.Certificate.SharedKeys.v07220, maskMove24), (EN.Certificate.SharedKeys.v12340, maskMove25), (EN.Certificate.SharedKeys.v09805, maskMove26), (EN.Certificate.SharedKeys.v12592, maskMove27), (EN.Certificate.SharedKeys.v09952, maskMove28), (EN.Certificate.SharedKeys.v12716, maskMove29), (EN.Certificate.SharedKeys.v13061, maskMove30), (EN.Certificate.SharedKeys.v13367, maskMove31)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-239479) 8388608, #[(⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01973, maskMove15), (EN.Certificate.SharedKeys.v04542, maskMove32), (EN.Certificate.SharedKeys.v06167, maskMove17), (EN.Certificate.SharedKeys.v06337, maskMove33), (EN.Certificate.SharedKeys.v08808, maskMove19), (EN.Certificate.SharedKeys.v06400, maskMove34), (EN.Certificate.SharedKeys.v08871, maskMove21), (EN.Certificate.SharedKeys.v09157, maskMove35), (EN.Certificate.SharedKeys.v12106, maskMove23), (EN.Certificate.SharedKeys.v12291, maskMove36), (EN.Certificate.SharedKeys.v12340, maskMove25), (EN.Certificate.SharedKeys.v12520, maskMove37), (EN.Certificate.SharedKeys.v12592, maskMove27), (EN.Certificate.SharedKeys.v12572, maskMove38), (EN.Certificate.SharedKeys.v12716, maskMove29), (EN.Certificate.SharedKeys.v13008, maskMove39), (EN.Certificate.SharedKeys.v13367, maskMove31)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-579975) 67108864, #[(⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01967, maskMove15), (EN.Certificate.SharedKeys.v05070, maskMove40), (EN.Certificate.SharedKeys.v06337, maskMove33), (EN.Certificate.SharedKeys.v07102, maskMove18), (EN.Certificate.SharedKeys.v08808, maskMove19), (EN.Certificate.SharedKeys.v08619, maskMove41), (EN.Certificate.SharedKeys.v09157, maskMove35), (EN.Certificate.SharedKeys.v11986, maskMove22), (EN.Certificate.SharedKeys.v12106, maskMove23), (EN.Certificate.SharedKeys.v09512, maskMove42), (EN.Certificate.SharedKeys.v12520, maskMove37), (EN.Certificate.SharedKeys.v09805, maskMove26), (EN.Certificate.SharedKeys.v12592, maskMove27), (EN.Certificate.SharedKeys.v12752, maskMove43), (EN.Certificate.SharedKeys.v13008, maskMove39), (EN.Certificate.SharedKeys.v13061, maskMove30), (EN.Certificate.SharedKeys.v13367, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-348333) 16777216, #[(⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01966, maskMove15), (EN.Certificate.SharedKeys.v05210, maskMove44), (EN.Certificate.SharedKeys.v06400, maskMove34), (EN.Certificate.SharedKeys.v07161, maskMove20), (EN.Certificate.SharedKeys.v08871, maskMove21), (EN.Certificate.SharedKeys.v08619, maskMove41), (EN.Certificate.SharedKeys.v09157, maskMove35), (EN.Certificate.SharedKeys.v11986, maskMove22), (EN.Certificate.SharedKeys.v12106, maskMove23), (EN.Certificate.SharedKeys.v09580, maskMove45), (EN.Certificate.SharedKeys.v12572, maskMove38), (EN.Certificate.SharedKeys.v09952, maskMove28), (EN.Certificate.SharedKeys.v12716, maskMove29), (EN.Certificate.SharedKeys.v12752, maskMove43), (EN.Certificate.SharedKeys.v13008, maskMove39), (EN.Certificate.SharedKeys.v13061, maskMove30), (EN.Certificate.SharedKeys.v13367, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2020753) 33554432, #[(⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01965, maskMove15), (EN.Certificate.SharedKeys.v06029, maskMove46), (EN.Certificate.SharedKeys.v12291, maskMove36), (EN.Certificate.SharedKeys.v07220, maskMove24), (EN.Certificate.SharedKeys.v12340, maskMove25), (EN.Certificate.SharedKeys.v09512, maskMove42), (EN.Certificate.SharedKeys.v12520, maskMove37), (EN.Certificate.SharedKeys.v09805, maskMove26), (EN.Certificate.SharedKeys.v12592, maskMove27), (EN.Certificate.SharedKeys.v09580, maskMove45), (EN.Certificate.SharedKeys.v12572, maskMove38), (EN.Certificate.SharedKeys.v09952, maskMove28), (EN.Certificate.SharedKeys.v12716, maskMove29), (EN.Certificate.SharedKeys.v12752, maskMove43), (EN.Certificate.SharedKeys.v13008, maskMove39), (EN.Certificate.SharedKeys.v13061, maskMove30), (EN.Certificate.SharedKeys.v13367, maskMove31)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-523879) 16777216, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00299, maskMove0), (EN.Certificate.SharedKeys.v00887, maskMove47), (EN.Certificate.SharedKeys.v01457, maskMove10), (EN.Certificate.SharedKeys.v01535, maskMove14), (EN.Certificate.SharedKeys.v02287, maskMove12), (EN.Certificate.SharedKeys.v02431, maskMove48), (EN.Certificate.SharedKeys.v02800, maskMove4), (EN.Certificate.SharedKeys.v02939, maskMove6), (EN.Certificate.SharedKeys.v03350, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (143) 524288, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00295, maskMove0), (EN.Certificate.SharedKeys.v01114, maskMove9), (EN.Certificate.SharedKeys.v01457, maskMove10), (EN.Certificate.SharedKeys.v02043, maskMove11), (EN.Certificate.SharedKeys.v02287, maskMove12), (EN.Certificate.SharedKeys.v02559, maskMove3), (EN.Certificate.SharedKeys.v02800, maskMove4), (EN.Certificate.SharedKeys.v03104, maskMove7), (EN.Certificate.SharedKeys.v03350, maskMove8)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (92789) 16777216, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00292, maskMove0), (EN.Certificate.SharedKeys.v01177, maskMove13), (EN.Certificate.SharedKeys.v01535, maskMove14), (EN.Certificate.SharedKeys.v02043, maskMove11), (EN.Certificate.SharedKeys.v02287, maskMove12), (EN.Certificate.SharedKeys.v02732, maskMove5), (EN.Certificate.SharedKeys.v02939, maskMove6), (EN.Certificate.SharedKeys.v03104, maskMove7), (EN.Certificate.SharedKeys.v03350, maskMove8)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2071) 2097152, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00290, maskMove0), (EN.Certificate.SharedKeys.v01964, maskMove1), (EN.Certificate.SharedKeys.v02431, maskMove48), (EN.Certificate.SharedKeys.v02559, maskMove3), (EN.Certificate.SharedKeys.v02800, maskMove4), (EN.Certificate.SharedKeys.v02732, maskMove5), (EN.Certificate.SharedKeys.v02939, maskMove6), (EN.Certificate.SharedKeys.v03104, maskMove7), (EN.Certificate.SharedKeys.v03350, maskMove8)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (342413) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00888, maskMove47), (EN.Certificate.SharedKeys.v03835, maskMove49), (EN.Certificate.SharedKeys.v04128, maskMove50), (EN.Certificate.SharedKeys.v04151, maskMove51), (EN.Certificate.SharedKeys.v04643, maskMove52), (EN.Certificate.SharedKeys.v04853, maskMove53), (EN.Certificate.SharedKeys.v05687, maskMove54), (EN.Certificate.SharedKeys.v05741, maskMove55), (EN.Certificate.SharedKeys.v06856, maskMove56), (EN.Certificate.SharedKeys.v04855, maskMove57), (EN.Certificate.SharedKeys.v05689, maskMove58), (EN.Certificate.SharedKeys.v05742, maskMove59), (EN.Certificate.SharedKeys.v06857, maskMove60), (EN.Certificate.SharedKeys.v07326, maskMove61), (EN.Certificate.SharedKeys.v07912, maskMove62), (EN.Certificate.SharedKeys.v07950, maskMove63), (EN.Certificate.SharedKeys.v08158, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-298203) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00878, maskMove47), (EN.Certificate.SharedKeys.v04787, maskMove65), (EN.Certificate.SharedKeys.v04855, maskMove57), (EN.Certificate.SharedKeys.v05493, maskMove66), (EN.Certificate.SharedKeys.v05689, maskMove58), (EN.Certificate.SharedKeys.v05584, maskMove67), (EN.Certificate.SharedKeys.v05742, maskMove59), (EN.Certificate.SharedKeys.v06657, maskMove68), (EN.Certificate.SharedKeys.v06857, maskMove60), (EN.Certificate.SharedKeys.v07216, maskMove69), (EN.Certificate.SharedKeys.v07326, maskMove61), (EN.Certificate.SharedKeys.v07712, maskMove70), (EN.Certificate.SharedKeys.v07912, maskMove62), (EN.Certificate.SharedKeys.v07750, maskMove71), (EN.Certificate.SharedKeys.v07950, maskMove63), (EN.Certificate.SharedKeys.v08068, maskMove72), (EN.Certificate.SharedKeys.v08158, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-188837) 16777216, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00884, maskMove47), (EN.Certificate.SharedKeys.v03968, maskMove73), (EN.Certificate.SharedKeys.v04128, maskMove50), (EN.Certificate.SharedKeys.v04561, maskMove74), (EN.Certificate.SharedKeys.v04643, maskMove52), (EN.Certificate.SharedKeys.v05491, maskMove75), (EN.Certificate.SharedKeys.v05687, maskMove54), (EN.Certificate.SharedKeys.v06656, maskMove76), (EN.Certificate.SharedKeys.v06856, maskMove56), (EN.Certificate.SharedKeys.v05493, maskMove66), (EN.Certificate.SharedKeys.v05689, maskMove58), (EN.Certificate.SharedKeys.v06657, maskMove68), (EN.Certificate.SharedKeys.v06857, maskMove60), (EN.Certificate.SharedKeys.v07712, maskMove70), (EN.Certificate.SharedKeys.v07912, maskMove62), (EN.Certificate.SharedKeys.v08068, maskMove72), (EN.Certificate.SharedKeys.v08158, maskMove64)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (400433) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00881, maskMove47), (EN.Certificate.SharedKeys.v03999, maskMove77), (EN.Certificate.SharedKeys.v04151, maskMove51), (EN.Certificate.SharedKeys.v04561, maskMove74), (EN.Certificate.SharedKeys.v04643, maskMove52), (EN.Certificate.SharedKeys.v05582, maskMove78), (EN.Certificate.SharedKeys.v05741, maskMove55), (EN.Certificate.SharedKeys.v06656, maskMove76), (EN.Certificate.SharedKeys.v06856, maskMove56), (EN.Certificate.SharedKeys.v05584, maskMove67), (EN.Certificate.SharedKeys.v05742, maskMove59), (EN.Certificate.SharedKeys.v06657, maskMove68), (EN.Certificate.SharedKeys.v06857, maskMove60), (EN.Certificate.SharedKeys.v07750, maskMove71), (EN.Certificate.SharedKeys.v07950, maskMove63), (EN.Certificate.SharedKeys.v08068, maskMove72), (EN.Certificate.SharedKeys.v08158, maskMove64)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133399
  destination := 2859
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (7667) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00879, maskMove0), (EN.Certificate.SharedKeys.v04783, maskMove1), (EN.Certificate.SharedKeys.v04853, maskMove2), (EN.Certificate.SharedKeys.v05491, maskMove3), (EN.Certificate.SharedKeys.v05687, maskMove4), (EN.Certificate.SharedKeys.v05582, maskMove5), (EN.Certificate.SharedKeys.v05741, maskMove6), (EN.Certificate.SharedKeys.v06656, maskMove7), (EN.Certificate.SharedKeys.v06856, maskMove8), (EN.Certificate.SharedKeys.v07216, maskMove9), (EN.Certificate.SharedKeys.v07326, maskMove10), (EN.Certificate.SharedKeys.v07712, maskMove11), (EN.Certificate.SharedKeys.v07912, maskMove12), (EN.Certificate.SharedKeys.v07750, maskMove13), (EN.Certificate.SharedKeys.v07950, maskMove14), (EN.Certificate.SharedKeys.v08068, maskMove15), (EN.Certificate.SharedKeys.v08158, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-49035) 4194304, #[(⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04788, maskMove17), (EN.Certificate.SharedKeys.v16191, maskMove18), (EN.Certificate.SharedKeys.v16751, maskMove19), (EN.Certificate.SharedKeys.v16791, maskMove20), (EN.Certificate.SharedKeys.v18164, maskMove21), (EN.Certificate.SharedKeys.v16802, maskMove22), (EN.Certificate.SharedKeys.v18179, maskMove23), (EN.Certificate.SharedKeys.v21672, maskMove24), (EN.Certificate.SharedKeys.v22004, maskMove25), (EN.Certificate.SharedKeys.v16815, maskMove26), (EN.Certificate.SharedKeys.v21708, maskMove27), (EN.Certificate.SharedKeys.v18298, maskMove28), (EN.Certificate.SharedKeys.v22271, maskMove29), (EN.Certificate.SharedKeys.v18322, maskMove30), (EN.Certificate.SharedKeys.v22298, maskMove31), (EN.Certificate.SharedKeys.v22404, maskMove32), (EN.Certificate.SharedKeys.v24381, maskMove33), (EN.Certificate.SharedKeys.v24139, maskMove34), (EN.Certificate.SharedKeys.v24201, maskMove35), (EN.Certificate.SharedKeys.v24516, maskMove36), (EN.Certificate.SharedKeys.v24820, maskMove37), (EN.Certificate.SharedKeys.v24530, maskMove38), (EN.Certificate.SharedKeys.v24828, maskMove39), (EN.Certificate.SharedKeys.v25101, maskMove40), (EN.Certificate.SharedKeys.v25347, maskMove41), (EN.Certificate.SharedKeys.v24570, maskMove42), (EN.Certificate.SharedKeys.v25201, maskMove43), (EN.Certificate.SharedKeys.v24941, maskMove44), (EN.Certificate.SharedKeys.v25398, maskMove45), (EN.Certificate.SharedKeys.v24958, maskMove46), (EN.Certificate.SharedKeys.v25416, maskMove47), (EN.Certificate.SharedKeys.v25457, maskMove48), (EN.Certificate.SharedKeys.v25575, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (130897) 67108864, #[(⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04787, maskMove17), (EN.Certificate.SharedKeys.v16408, maskMove50), (EN.Certificate.SharedKeys.v16751, maskMove19), (EN.Certificate.SharedKeys.v18027, maskMove51), (EN.Certificate.SharedKeys.v18164, maskMove21), (EN.Certificate.SharedKeys.v18034, maskMove52), (EN.Certificate.SharedKeys.v18179, maskMove23), (EN.Certificate.SharedKeys.v21934, maskMove53), (EN.Certificate.SharedKeys.v22004, maskMove25), (EN.Certificate.SharedKeys.v21685, maskMove54), (EN.Certificate.SharedKeys.v21708, maskMove27), (EN.Certificate.SharedKeys.v22181, maskMove55), (EN.Certificate.SharedKeys.v22271, maskMove29), (EN.Certificate.SharedKeys.v22198, maskMove56), (EN.Certificate.SharedKeys.v22298, maskMove31), (EN.Certificate.SharedKeys.v24333, maskMove57), (EN.Certificate.SharedKeys.v24381, maskMove33), (EN.Certificate.SharedKeys.v22104, maskMove58), (EN.Certificate.SharedKeys.v24201, maskMove35), (EN.Certificate.SharedKeys.v24765, maskMove59), (EN.Certificate.SharedKeys.v24820, maskMove37), (EN.Certificate.SharedKeys.v24773, maskMove60), (EN.Certificate.SharedKeys.v24828, maskMove39), (EN.Certificate.SharedKeys.v25318, maskMove61), (EN.Certificate.SharedKeys.v25347, maskMove41), (EN.Certificate.SharedKeys.v25155, maskMove62), (EN.Certificate.SharedKeys.v25201, maskMove43), (EN.Certificate.SharedKeys.v25362, maskMove63), (EN.Certificate.SharedKeys.v25398, maskMove45), (EN.Certificate.SharedKeys.v25380, maskMove64), (EN.Certificate.SharedKeys.v25416, maskMove47), (EN.Certificate.SharedKeys.v25517, maskMove65), (EN.Certificate.SharedKeys.v25575, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (49313) 16777216, #[(⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04786, maskMove17), (EN.Certificate.SharedKeys.v16694, maskMove66), (EN.Certificate.SharedKeys.v16791, maskMove20), (EN.Certificate.SharedKeys.v18027, maskMove51), (EN.Certificate.SharedKeys.v18164, maskMove21), (EN.Certificate.SharedKeys.v21649, maskMove67), (EN.Certificate.SharedKeys.v21672, maskMove24), (EN.Certificate.SharedKeys.v21934, maskMove53), (EN.Certificate.SharedKeys.v22004, maskMove25), (EN.Certificate.SharedKeys.v18216, maskMove68), (EN.Certificate.SharedKeys.v18298, maskMove28), (EN.Certificate.SharedKeys.v22181, maskMove55), (EN.Certificate.SharedKeys.v22271, maskMove29), (EN.Certificate.SharedKeys.v22326, maskMove69), (EN.Certificate.SharedKeys.v22404, maskMove32), (EN.Certificate.SharedKeys.v24333, maskMove57), (EN.Certificate.SharedKeys.v24381, maskMove33), (EN.Certificate.SharedKeys.v24480, maskMove70), (EN.Certificate.SharedKeys.v24516, maskMove36), (EN.Certificate.SharedKeys.v24765, maskMove59), (EN.Certificate.SharedKeys.v24820, maskMove37), (EN.Certificate.SharedKeys.v25062, maskMove71), (EN.Certificate.SharedKeys.v25101, maskMove40), (EN.Certificate.SharedKeys.v25318, maskMove61), (EN.Certificate.SharedKeys.v25347, maskMove41), (EN.Certificate.SharedKeys.v24886, maskMove72), (EN.Certificate.SharedKeys.v24941, maskMove44), (EN.Certificate.SharedKeys.v25362, maskMove63), (EN.Certificate.SharedKeys.v25398, maskMove45), (EN.Certificate.SharedKeys.v25428, maskMove73), (EN.Certificate.SharedKeys.v25457, maskMove48), (EN.Certificate.SharedKeys.v25517, maskMove65), (EN.Certificate.SharedKeys.v25575, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (80921) 16777216, #[(⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04785, maskMove17), (EN.Certificate.SharedKeys.v16707, maskMove74), (EN.Certificate.SharedKeys.v16802, maskMove22), (EN.Certificate.SharedKeys.v18034, maskMove52), (EN.Certificate.SharedKeys.v18179, maskMove23), (EN.Certificate.SharedKeys.v21649, maskMove67), (EN.Certificate.SharedKeys.v21672, maskMove24), (EN.Certificate.SharedKeys.v21934, maskMove53), (EN.Certificate.SharedKeys.v22004, maskMove25), (EN.Certificate.SharedKeys.v18231, maskMove75), (EN.Certificate.SharedKeys.v18322, maskMove30), (EN.Certificate.SharedKeys.v22198, maskMove56), (EN.Certificate.SharedKeys.v22298, maskMove31), (EN.Certificate.SharedKeys.v22326, maskMove69), (EN.Certificate.SharedKeys.v22404, maskMove32), (EN.Certificate.SharedKeys.v24333, maskMove57), (EN.Certificate.SharedKeys.v24381, maskMove33), (EN.Certificate.SharedKeys.v24501, maskMove76), (EN.Certificate.SharedKeys.v24530, maskMove38), (EN.Certificate.SharedKeys.v24773, maskMove60), (EN.Certificate.SharedKeys.v24828, maskMove39), (EN.Certificate.SharedKeys.v25062, maskMove71), (EN.Certificate.SharedKeys.v25101, maskMove40), (EN.Certificate.SharedKeys.v25318, maskMove61), (EN.Certificate.SharedKeys.v25347, maskMove41), (EN.Certificate.SharedKeys.v24903, maskMove77), (EN.Certificate.SharedKeys.v24958, maskMove46), (EN.Certificate.SharedKeys.v25380, maskMove64), (EN.Certificate.SharedKeys.v25416, maskMove47), (EN.Certificate.SharedKeys.v25428, maskMove73), (EN.Certificate.SharedKeys.v25457, maskMove48), (EN.Certificate.SharedKeys.v25517, maskMove65), (EN.Certificate.SharedKeys.v25575, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1633713) 67108864, #[(⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04784, maskMove17), (EN.Certificate.SharedKeys.v16722, maskMove78), (EN.Certificate.SharedKeys.v16815, maskMove26), (EN.Certificate.SharedKeys.v21685, maskMove54), (EN.Certificate.SharedKeys.v21708, maskMove27), (EN.Certificate.SharedKeys.v18216, maskMove68), (EN.Certificate.SharedKeys.v18298, maskMove28), (EN.Certificate.SharedKeys.v22181, maskMove55), (EN.Certificate.SharedKeys.v22271, maskMove29), (EN.Certificate.SharedKeys.v18231, maskMove75), (EN.Certificate.SharedKeys.v18322, maskMove30), (EN.Certificate.SharedKeys.v22198, maskMove56), (EN.Certificate.SharedKeys.v22298, maskMove31), (EN.Certificate.SharedKeys.v22326, maskMove69), (EN.Certificate.SharedKeys.v22404, maskMove32), (EN.Certificate.SharedKeys.v24333, maskMove57), (EN.Certificate.SharedKeys.v24381, maskMove33), (EN.Certificate.SharedKeys.v24543, maskMove79), (EN.Certificate.SharedKeys.v24570, maskMove42), (EN.Certificate.SharedKeys.v25155, maskMove62), (EN.Certificate.SharedKeys.v25201, maskMove43), (EN.Certificate.SharedKeys.v24886, maskMove72), (EN.Certificate.SharedKeys.v24941, maskMove44), (EN.Certificate.SharedKeys.v25362, maskMove63), (EN.Certificate.SharedKeys.v25398, maskMove45), (EN.Certificate.SharedKeys.v24903, maskMove77), (EN.Certificate.SharedKeys.v24958, maskMove46), (EN.Certificate.SharedKeys.v25380, maskMove64), (EN.Certificate.SharedKeys.v25416, maskMove47), (EN.Certificate.SharedKeys.v25428, maskMove73), (EN.Certificate.SharedKeys.v25457, maskMove48), (EN.Certificate.SharedKeys.v25517, maskMove65), (EN.Certificate.SharedKeys.v25575, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-757789) 16777216, #[(⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04783, maskMove17), (EN.Certificate.SharedKeys.v21762, maskMove80), (EN.Certificate.SharedKeys.v24139, maskMove34), (EN.Certificate.SharedKeys.v22104, maskMove58), (EN.Certificate.SharedKeys.v24201, maskMove35), (EN.Certificate.SharedKeys.v24480, maskMove70), (EN.Certificate.SharedKeys.v24516, maskMove36), (EN.Certificate.SharedKeys.v24765, maskMove59), (EN.Certificate.SharedKeys.v24820, maskMove37), (EN.Certificate.SharedKeys.v24501, maskMove76), (EN.Certificate.SharedKeys.v24530, maskMove38), (EN.Certificate.SharedKeys.v24773, maskMove60), (EN.Certificate.SharedKeys.v24828, maskMove39), (EN.Certificate.SharedKeys.v25062, maskMove71), (EN.Certificate.SharedKeys.v25101, maskMove40), (EN.Certificate.SharedKeys.v25318, maskMove61), (EN.Certificate.SharedKeys.v25347, maskMove41), (EN.Certificate.SharedKeys.v24543, maskMove79), (EN.Certificate.SharedKeys.v24570, maskMove42), (EN.Certificate.SharedKeys.v25155, maskMove62), (EN.Certificate.SharedKeys.v25201, maskMove43), (EN.Certificate.SharedKeys.v24886, maskMove72), (EN.Certificate.SharedKeys.v24941, maskMove44), (EN.Certificate.SharedKeys.v25362, maskMove63), (EN.Certificate.SharedKeys.v25398, maskMove45), (EN.Certificate.SharedKeys.v24903, maskMove77), (EN.Certificate.SharedKeys.v24958, maskMove46), (EN.Certificate.SharedKeys.v25380, maskMove64), (EN.Certificate.SharedKeys.v25416, maskMove47), (EN.Certificate.SharedKeys.v25428, maskMove73), (EN.Certificate.SharedKeys.v25457, maskMove48), (EN.Certificate.SharedKeys.v25517, maskMove65), (EN.Certificate.SharedKeys.v25575, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2493457) 33554432, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00110, maskMove81), (EN.Certificate.SharedKeys.v00324, maskMove82), (EN.Certificate.SharedKeys.v00570, maskMove83), (EN.Certificate.SharedKeys.v00570, maskMove84), (EN.Certificate.SharedKeys.v00713, maskMove85)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4083347) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00107, maskMove86), (EN.Certificate.SharedKeys.v00379, maskMove87), (EN.Certificate.SharedKeys.v00570, maskMove83), (EN.Certificate.SharedKeys.v00641, maskMove88), (EN.Certificate.SharedKeys.v00713, maskMove85)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4083347) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-253225) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00325, maskMove82), (EN.Certificate.SharedKeys.v00901, maskMove89), (EN.Certificate.SharedKeys.v01478, maskMove90), (EN.Certificate.SharedKeys.v01478, maskMove91), (EN.Certificate.SharedKeys.v02304, maskMove92), (EN.Certificate.SharedKeys.v02459, maskMove93), (EN.Certificate.SharedKeys.v02857, maskMove94), (EN.Certificate.SharedKeys.v02857, maskMove95), (EN.Certificate.SharedKeys.v03368, maskMove96)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3475143) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00319, maskMove82), (EN.Certificate.SharedKeys.v01989, maskMove97), (EN.Certificate.SharedKeys.v02459, maskMove93), (EN.Certificate.SharedKeys.v02603, maskMove98), (EN.Certificate.SharedKeys.v02857, maskMove94), (EN.Certificate.SharedKeys.v02603, maskMove99), (EN.Certificate.SharedKeys.v02857, maskMove95), (EN.Certificate.SharedKeys.v03122, maskMove100), (EN.Certificate.SharedKeys.v03368, maskMove96)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-498401) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00321, maskMove101), (EN.Certificate.SharedKeys.v01136, maskMove102), (EN.Certificate.SharedKeys.v01478, maskMove90), (EN.Certificate.SharedKeys.v02061, maskMove103), (EN.Certificate.SharedKeys.v02304, maskMove92), (EN.Certificate.SharedKeys.v02603, maskMove98), (EN.Certificate.SharedKeys.v02857, maskMove94), (EN.Certificate.SharedKeys.v03122, maskMove100), (EN.Certificate.SharedKeys.v03368, maskMove96)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-498401) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-89591) 2097152, #[(⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01985, maskMove104), (EN.Certificate.SharedKeys.v04794, maskMove105), (EN.Certificate.SharedKeys.v06173, maskMove106), (EN.Certificate.SharedKeys.v07115, maskMove107), (EN.Certificate.SharedKeys.v08822, maskMove108), (EN.Certificate.SharedKeys.v07115, maskMove109), (EN.Certificate.SharedKeys.v08822, maskMove110), (EN.Certificate.SharedKeys.v11992, maskMove111), (EN.Certificate.SharedKeys.v12112, maskMove112), (EN.Certificate.SharedKeys.v07225, maskMove113), (EN.Certificate.SharedKeys.v12352, maskMove114), (EN.Certificate.SharedKeys.v09826, maskMove115), (EN.Certificate.SharedKeys.v12613, maskMove116), (EN.Certificate.SharedKeys.v09826, maskMove117), (EN.Certificate.SharedKeys.v12613, maskMove118), (EN.Certificate.SharedKeys.v13067, maskMove119), (EN.Certificate.SharedKeys.v13373, maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3590667) 67108864, #[(⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01989, maskMove104), (EN.Certificate.SharedKeys.v04547, maskMove121), (EN.Certificate.SharedKeys.v06173, maskMove106), (EN.Certificate.SharedKeys.v06358, maskMove122), (EN.Certificate.SharedKeys.v08822, maskMove108), (EN.Certificate.SharedKeys.v06358, maskMove123), (EN.Certificate.SharedKeys.v08822, maskMove110), (EN.Certificate.SharedKeys.v09170, maskMove124), (EN.Certificate.SharedKeys.v12112, maskMove112), (EN.Certificate.SharedKeys.v12302, maskMove125), (EN.Certificate.SharedKeys.v12352, maskMove114), (EN.Certificate.SharedKeys.v12534, maskMove126), (EN.Certificate.SharedKeys.v12613, maskMove116), (EN.Certificate.SharedKeys.v12534, maskMove127), (EN.Certificate.SharedKeys.v12613, maskMove118), (EN.Certificate.SharedKeys.v13014, maskMove128), (EN.Certificate.SharedKeys.v13373, maskMove120)]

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

end EN.Certificate.ReplayDegreeRows.Rows04128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1050683) 33554432, #[(⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01984, maskMove0), (EN.Certificate.SharedKeys.v05105, maskMove1), (EN.Certificate.SharedKeys.v06358, maskMove2), (EN.Certificate.SharedKeys.v07115, maskMove3), (EN.Certificate.SharedKeys.v08822, maskMove4), (EN.Certificate.SharedKeys.v08633, maskMove5), (EN.Certificate.SharedKeys.v09170, maskMove6), (EN.Certificate.SharedKeys.v11992, maskMove7), (EN.Certificate.SharedKeys.v12112, maskMove8), (EN.Certificate.SharedKeys.v09526, maskMove9), (EN.Certificate.SharedKeys.v12534, maskMove10), (EN.Certificate.SharedKeys.v09826, maskMove11), (EN.Certificate.SharedKeys.v12613, maskMove12), (EN.Certificate.SharedKeys.v12758, maskMove13), (EN.Certificate.SharedKeys.v13014, maskMove14), (EN.Certificate.SharedKeys.v13067, maskMove15), (EN.Certificate.SharedKeys.v13373, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1050683) 33554432, #[(⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4556019) 67108864, #[(⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01983, maskMove17), (EN.Certificate.SharedKeys.v06035, maskMove18), (EN.Certificate.SharedKeys.v12302, maskMove19), (EN.Certificate.SharedKeys.v07225, maskMove20), (EN.Certificate.SharedKeys.v12352, maskMove21), (EN.Certificate.SharedKeys.v09526, maskMove9), (EN.Certificate.SharedKeys.v12534, maskMove10), (EN.Certificate.SharedKeys.v09826, maskMove11), (EN.Certificate.SharedKeys.v12613, maskMove12), (EN.Certificate.SharedKeys.v09526, maskMove22), (EN.Certificate.SharedKeys.v12534, maskMove23), (EN.Certificate.SharedKeys.v09826, maskMove24), (EN.Certificate.SharedKeys.v12613, maskMove25), (EN.Certificate.SharedKeys.v12758, maskMove13), (EN.Certificate.SharedKeys.v13014, maskMove14), (EN.Certificate.SharedKeys.v13067, maskMove15), (EN.Certificate.SharedKeys.v13373, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (393225) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00324, maskMove26), (EN.Certificate.SharedKeys.v00900, maskMove27), (EN.Certificate.SharedKeys.v01477, maskMove28), (EN.Certificate.SharedKeys.v01477, maskMove29), (EN.Certificate.SharedKeys.v02303, maskMove30), (EN.Certificate.SharedKeys.v02457, maskMove31), (EN.Certificate.SharedKeys.v02855, maskMove32), (EN.Certificate.SharedKeys.v02855, maskMove33), (EN.Certificate.SharedKeys.v03367, maskMove34)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (364989) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00320, maskMove35), (EN.Certificate.SharedKeys.v01135, maskMove36), (EN.Certificate.SharedKeys.v01477, maskMove28), (EN.Certificate.SharedKeys.v02060, maskMove37), (EN.Certificate.SharedKeys.v02303, maskMove30), (EN.Certificate.SharedKeys.v02601, maskMove38), (EN.Certificate.SharedKeys.v02855, maskMove32), (EN.Certificate.SharedKeys.v03121, maskMove39), (EN.Certificate.SharedKeys.v03367, maskMove34)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (364989) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1180853) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00318, maskMove26), (EN.Certificate.SharedKeys.v01982, maskMove40), (EN.Certificate.SharedKeys.v02457, maskMove31), (EN.Certificate.SharedKeys.v02601, maskMove38), (EN.Certificate.SharedKeys.v02855, maskMove32), (EN.Certificate.SharedKeys.v02601, maskMove41), (EN.Certificate.SharedKeys.v02855, maskMove33), (EN.Certificate.SharedKeys.v03121, maskMove39), (EN.Certificate.SharedKeys.v03367, maskMove34)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-485557) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00901, maskMove27), (EN.Certificate.SharedKeys.v03840, maskMove42), (EN.Certificate.SharedKeys.v04133, maskMove43), (EN.Certificate.SharedKeys.v04133, maskMove44), (EN.Certificate.SharedKeys.v04648, maskMove45), (EN.Certificate.SharedKeys.v04864, maskMove46), (EN.Certificate.SharedKeys.v05706, maskMove47), (EN.Certificate.SharedKeys.v05706, maskMove48), (EN.Certificate.SharedKeys.v06863, maskMove49), (EN.Certificate.SharedKeys.v04866, maskMove50), (EN.Certificate.SharedKeys.v05708, maskMove51), (EN.Certificate.SharedKeys.v05708, maskMove52), (EN.Certificate.SharedKeys.v06864, maskMove53), (EN.Certificate.SharedKeys.v07332, maskMove54), (EN.Certificate.SharedKeys.v07918, maskMove55), (EN.Certificate.SharedKeys.v07918, maskMove56), (EN.Certificate.SharedKeys.v08164, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-39539) 8388608, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00894, maskMove27), (EN.Certificate.SharedKeys.v04793, maskMove58), (EN.Certificate.SharedKeys.v04866, maskMove50), (EN.Certificate.SharedKeys.v05507, maskMove59), (EN.Certificate.SharedKeys.v05708, maskMove51), (EN.Certificate.SharedKeys.v05507, maskMove60), (EN.Certificate.SharedKeys.v05708, maskMove52), (EN.Certificate.SharedKeys.v06664, maskMove61), (EN.Certificate.SharedKeys.v06864, maskMove53), (EN.Certificate.SharedKeys.v07222, maskMove62), (EN.Certificate.SharedKeys.v07332, maskMove54), (EN.Certificate.SharedKeys.v07718, maskMove63), (EN.Certificate.SharedKeys.v07918, maskMove55), (EN.Certificate.SharedKeys.v07718, maskMove64), (EN.Certificate.SharedKeys.v07918, maskMove56), (EN.Certificate.SharedKeys.v08074, maskMove65), (EN.Certificate.SharedKeys.v08164, maskMove57)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-5897) 67108864, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00897, maskMove66), (EN.Certificate.SharedKeys.v03974, maskMove67), (EN.Certificate.SharedKeys.v04133, maskMove43), (EN.Certificate.SharedKeys.v04567, maskMove68), (EN.Certificate.SharedKeys.v04648, maskMove45), (EN.Certificate.SharedKeys.v05505, maskMove69), (EN.Certificate.SharedKeys.v05706, maskMove47), (EN.Certificate.SharedKeys.v06663, maskMove70), (EN.Certificate.SharedKeys.v06863, maskMove49), (EN.Certificate.SharedKeys.v05507, maskMove59), (EN.Certificate.SharedKeys.v05708, maskMove51), (EN.Certificate.SharedKeys.v06664, maskMove61), (EN.Certificate.SharedKeys.v06864, maskMove53), (EN.Certificate.SharedKeys.v07718, maskMove63), (EN.Certificate.SharedKeys.v07918, maskMove55), (EN.Certificate.SharedKeys.v08074, maskMove65), (EN.Certificate.SharedKeys.v08164, maskMove57)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5897) 67108864, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-220819) 8388608, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00895, maskMove27), (EN.Certificate.SharedKeys.v04790, maskMove71), (EN.Certificate.SharedKeys.v04864, maskMove46), (EN.Certificate.SharedKeys.v05505, maskMove69), (EN.Certificate.SharedKeys.v05706, maskMove47), (EN.Certificate.SharedKeys.v05505, maskMove72), (EN.Certificate.SharedKeys.v05706, maskMove48), (EN.Certificate.SharedKeys.v06663, maskMove70), (EN.Certificate.SharedKeys.v06863, maskMove49), (EN.Certificate.SharedKeys.v07222, maskMove62), (EN.Certificate.SharedKeys.v07332, maskMove54), (EN.Certificate.SharedKeys.v07718, maskMove63), (EN.Certificate.SharedKeys.v07918, maskMove55), (EN.Certificate.SharedKeys.v07718, maskMove64), (EN.Certificate.SharedKeys.v07918, maskMove56), (EN.Certificate.SharedKeys.v08074, maskMove65), (EN.Certificate.SharedKeys.v08164, maskMove57)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-349873) 67108864, #[(⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04794, maskMove73), (EN.Certificate.SharedKeys.v16192, maskMove74), (EN.Certificate.SharedKeys.v16752, maskMove75), (EN.Certificate.SharedKeys.v16793, maskMove76), (EN.Certificate.SharedKeys.v18166, maskMove77), (EN.Certificate.SharedKeys.v16793, maskMove78), (EN.Certificate.SharedKeys.v18166, maskMove79), (EN.Certificate.SharedKeys.v21673, maskMove80), (EN.Certificate.SharedKeys.v22005, maskMove81), (EN.Certificate.SharedKeys.v16816, maskMove82), (EN.Certificate.SharedKeys.v21710, maskMove83), (EN.Certificate.SharedKeys.v18301, maskMove84), (EN.Certificate.SharedKeys.v22274, maskMove85), (EN.Certificate.SharedKeys.v18301, maskMove86), (EN.Certificate.SharedKeys.v22274, maskMove87), (EN.Certificate.SharedKeys.v22405, maskMove88), (EN.Certificate.SharedKeys.v24382, maskMove89), (EN.Certificate.SharedKeys.v24141, maskMove90), (EN.Certificate.SharedKeys.v24202, maskMove91), (EN.Certificate.SharedKeys.v24520, maskMove92), (EN.Certificate.SharedKeys.v24821, maskMove93), (EN.Certificate.SharedKeys.v24520, maskMove94), (EN.Certificate.SharedKeys.v24821, maskMove95), (EN.Certificate.SharedKeys.v25102, maskMove96), (EN.Certificate.SharedKeys.v25348, maskMove97), (EN.Certificate.SharedKeys.v24571, maskMove98), (EN.Certificate.SharedKeys.v25203, maskMove99), (EN.Certificate.SharedKeys.v24943, maskMove100), (EN.Certificate.SharedKeys.v25400, maskMove101), (EN.Certificate.SharedKeys.v24943, maskMove102), (EN.Certificate.SharedKeys.v25400, maskMove103), (EN.Certificate.SharedKeys.v25458, maskMove104), (EN.Certificate.SharedKeys.v25576, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1601901) 33554432, #[(⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04793, maskMove73), (EN.Certificate.SharedKeys.v16409, maskMove106), (EN.Certificate.SharedKeys.v16752, maskMove75), (EN.Certificate.SharedKeys.v18028, maskMove107), (EN.Certificate.SharedKeys.v18166, maskMove77), (EN.Certificate.SharedKeys.v18028, maskMove108), (EN.Certificate.SharedKeys.v18166, maskMove79), (EN.Certificate.SharedKeys.v21935, maskMove109), (EN.Certificate.SharedKeys.v22005, maskMove81), (EN.Certificate.SharedKeys.v21687, maskMove110), (EN.Certificate.SharedKeys.v21710, maskMove83), (EN.Certificate.SharedKeys.v22183, maskMove111), (EN.Certificate.SharedKeys.v22274, maskMove85), (EN.Certificate.SharedKeys.v22183, maskMove112), (EN.Certificate.SharedKeys.v22274, maskMove87), (EN.Certificate.SharedKeys.v24334, maskMove113), (EN.Certificate.SharedKeys.v24382, maskMove89), (EN.Certificate.SharedKeys.v22105, maskMove114), (EN.Certificate.SharedKeys.v24202, maskMove91), (EN.Certificate.SharedKeys.v24766, maskMove115), (EN.Certificate.SharedKeys.v24821, maskMove93), (EN.Certificate.SharedKeys.v24766, maskMove116), (EN.Certificate.SharedKeys.v24821, maskMove95), (EN.Certificate.SharedKeys.v25319, maskMove117), (EN.Certificate.SharedKeys.v25348, maskMove97), (EN.Certificate.SharedKeys.v25157, maskMove118), (EN.Certificate.SharedKeys.v25203, maskMove99), (EN.Certificate.SharedKeys.v25364, maskMove119), (EN.Certificate.SharedKeys.v25400, maskMove101), (EN.Certificate.SharedKeys.v25364, maskMove120), (EN.Certificate.SharedKeys.v25400, maskMove103), (EN.Certificate.SharedKeys.v25518, maskMove121), (EN.Certificate.SharedKeys.v25576, maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2328947) 67108864, #[(⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04792, maskMove122), (EN.Certificate.SharedKeys.v16696, maskMove123), (EN.Certificate.SharedKeys.v16793, maskMove76), (EN.Certificate.SharedKeys.v18028, maskMove107), (EN.Certificate.SharedKeys.v18166, maskMove77), (EN.Certificate.SharedKeys.v21650, maskMove124), (EN.Certificate.SharedKeys.v21673, maskMove80), (EN.Certificate.SharedKeys.v21935, maskMove109), (EN.Certificate.SharedKeys.v22005, maskMove81), (EN.Certificate.SharedKeys.v18218, maskMove125), (EN.Certificate.SharedKeys.v18301, maskMove84), (EN.Certificate.SharedKeys.v22183, maskMove111), (EN.Certificate.SharedKeys.v22274, maskMove85), (EN.Certificate.SharedKeys.v22327, maskMove126), (EN.Certificate.SharedKeys.v22405, maskMove88), (EN.Certificate.SharedKeys.v24334, maskMove113), (EN.Certificate.SharedKeys.v24382, maskMove89), (EN.Certificate.SharedKeys.v24483, maskMove127), (EN.Certificate.SharedKeys.v24520, maskMove92), (EN.Certificate.SharedKeys.v24766, maskMove115), (EN.Certificate.SharedKeys.v24821, maskMove93), (EN.Certificate.SharedKeys.v25063, maskMove128), (EN.Certificate.SharedKeys.v25102, maskMove96), (EN.Certificate.SharedKeys.v25319, maskMove117), (EN.Certificate.SharedKeys.v25348, maskMove97), (EN.Certificate.SharedKeys.v24888, maskMove129), (EN.Certificate.SharedKeys.v24943, maskMove100), (EN.Certificate.SharedKeys.v25364, maskMove119), (EN.Certificate.SharedKeys.v25400, maskMove101), (EN.Certificate.SharedKeys.v25429, maskMove130), (EN.Certificate.SharedKeys.v25458, maskMove104), (EN.Certificate.SharedKeys.v25518, maskMove121), (EN.Certificate.SharedKeys.v25576, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2328947) 67108864, #[(⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04144
end
