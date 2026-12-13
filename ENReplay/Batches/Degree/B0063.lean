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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04032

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
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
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
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (727639) 67108864, #[(⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01841, maskMove0), (EN.Certificate.SharedKeys.v05175, maskMove1), (EN.Certificate.SharedKeys.v06211, maskMove2), (EN.Certificate.SharedKeys.v07134, maskMove3), (EN.Certificate.SharedKeys.v08661, maskMove4), (EN.Certificate.SharedKeys.v08541, maskMove5), (EN.Certificate.SharedKeys.v09091, maskMove6), (EN.Certificate.SharedKeys.v11946, maskMove7), (EN.Certificate.SharedKeys.v12023, maskMove8), (EN.Certificate.SharedKeys.v09540, maskMove9), (EN.Certificate.SharedKeys.v12547, maskMove10), (EN.Certificate.SharedKeys.v09910, maskMove11), (EN.Certificate.SharedKeys.v12677, maskMove12), (EN.Certificate.SharedKeys.v12801, maskMove13), (EN.Certificate.SharedKeys.v12963, maskMove14), (EN.Certificate.SharedKeys.v13110, maskMove15), (EN.Certificate.SharedKeys.v13322, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (727639) 67108864, #[(⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-401633) 8388608, #[(⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01840, maskMove17), (EN.Certificate.SharedKeys.v06055, maskMove18), (EN.Certificate.SharedKeys.v12321, maskMove19), (EN.Certificate.SharedKeys.v07251, maskMove20), (EN.Certificate.SharedKeys.v12377, maskMove21), (EN.Certificate.SharedKeys.v09540, maskMove9), (EN.Certificate.SharedKeys.v12547, maskMove10), (EN.Certificate.SharedKeys.v09910, maskMove11), (EN.Certificate.SharedKeys.v12677, maskMove12), (EN.Certificate.SharedKeys.v09540, maskMove22), (EN.Certificate.SharedKeys.v12547, maskMove23), (EN.Certificate.SharedKeys.v09910, maskMove24), (EN.Certificate.SharedKeys.v12677, maskMove25), (EN.Certificate.SharedKeys.v12801, maskMove13), (EN.Certificate.SharedKeys.v12963, maskMove14), (EN.Certificate.SharedKeys.v13110, maskMove15), (EN.Certificate.SharedKeys.v13322, maskMove16)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-213551) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00954, maskMove26), (EN.Certificate.SharedKeys.v03856, maskMove27), (EN.Certificate.SharedKeys.v04182, maskMove28), (EN.Certificate.SharedKeys.v04182, maskMove29), (EN.Certificate.SharedKeys.v04671, maskMove30), (EN.Certificate.SharedKeys.v04856, maskMove31), (EN.Certificate.SharedKeys.v05743, maskMove32), (EN.Certificate.SharedKeys.v05743, maskMove33), (EN.Certificate.SharedKeys.v06912, maskMove34), (EN.Certificate.SharedKeys.v04887, maskMove35), (EN.Certificate.SharedKeys.v05781, maskMove36), (EN.Certificate.SharedKeys.v05781, maskMove37), (EN.Certificate.SharedKeys.v06942, maskMove38), (EN.Certificate.SharedKeys.v07358, maskMove39), (EN.Certificate.SharedKeys.v07983, maskMove40), (EN.Certificate.SharedKeys.v07983, maskMove41), (EN.Certificate.SharedKeys.v08199, maskMove42)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (2895153) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00946, maskMove26), (EN.Certificate.SharedKeys.v04755, maskMove43), (EN.Certificate.SharedKeys.v04856, maskMove31), (EN.Certificate.SharedKeys.v05542, maskMove44), (EN.Certificate.SharedKeys.v05743, maskMove32), (EN.Certificate.SharedKeys.v05542, maskMove45), (EN.Certificate.SharedKeys.v05743, maskMove33), (EN.Certificate.SharedKeys.v06712, maskMove46), (EN.Certificate.SharedKeys.v06912, maskMove34), (EN.Certificate.SharedKeys.v07248, maskMove47), (EN.Certificate.SharedKeys.v07358, maskMove39), (EN.Certificate.SharedKeys.v07783, maskMove48), (EN.Certificate.SharedKeys.v07983, maskMove40), (EN.Certificate.SharedKeys.v07783, maskMove49), (EN.Certificate.SharedKeys.v07983, maskMove41), (EN.Certificate.SharedKeys.v08109, maskMove50), (EN.Certificate.SharedKeys.v08199, maskMove42)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-71787) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00949, maskMove51), (EN.Certificate.SharedKeys.v04025, maskMove52), (EN.Certificate.SharedKeys.v04182, maskMove28), (EN.Certificate.SharedKeys.v04598, maskMove53), (EN.Certificate.SharedKeys.v04671, maskMove30), (EN.Certificate.SharedKeys.v05542, maskMove44), (EN.Certificate.SharedKeys.v05743, maskMove32), (EN.Certificate.SharedKeys.v06712, maskMove46), (EN.Certificate.SharedKeys.v06912, maskMove34), (EN.Certificate.SharedKeys.v05617, maskMove54), (EN.Certificate.SharedKeys.v05781, maskMove36), (EN.Certificate.SharedKeys.v06742, maskMove55), (EN.Certificate.SharedKeys.v06942, maskMove38), (EN.Certificate.SharedKeys.v07783, maskMove48), (EN.Certificate.SharedKeys.v07983, maskMove40), (EN.Certificate.SharedKeys.v08109, maskMove50), (EN.Certificate.SharedKeys.v08199, maskMove42)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-71787) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3811107) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00945, maskMove26), (EN.Certificate.SharedKeys.v04817, maskMove56), (EN.Certificate.SharedKeys.v04887, maskMove35), (EN.Certificate.SharedKeys.v05617, maskMove54), (EN.Certificate.SharedKeys.v05781, maskMove36), (EN.Certificate.SharedKeys.v05617, maskMove57), (EN.Certificate.SharedKeys.v05781, maskMove37), (EN.Certificate.SharedKeys.v06742, maskMove55), (EN.Certificate.SharedKeys.v06942, maskMove38), (EN.Certificate.SharedKeys.v07248, maskMove47), (EN.Certificate.SharedKeys.v07358, maskMove39), (EN.Certificate.SharedKeys.v07783, maskMove48), (EN.Certificate.SharedKeys.v07983, maskMove40), (EN.Certificate.SharedKeys.v07783, maskMove49), (EN.Certificate.SharedKeys.v07983, maskMove41), (EN.Certificate.SharedKeys.v08109, maskMove50), (EN.Certificate.SharedKeys.v08199, maskMove42)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1458969) 33554432, #[(⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04756, maskMove58), (EN.Certificate.SharedKeys.v16186, maskMove59), (EN.Certificate.SharedKeys.v16744, maskMove60), (EN.Certificate.SharedKeys.v16797, maskMove61), (EN.Certificate.SharedKeys.v18155, maskMove62), (EN.Certificate.SharedKeys.v16797, maskMove63), (EN.Certificate.SharedKeys.v18155, maskMove64), (EN.Certificate.SharedKeys.v21667, maskMove65), (EN.Certificate.SharedKeys.v21989, maskMove66), (EN.Certificate.SharedKeys.v16821, maskMove67), (EN.Certificate.SharedKeys.v21715, maskMove68), (EN.Certificate.SharedKeys.v18315, maskMove69), (EN.Certificate.SharedKeys.v22290, maskMove70), (EN.Certificate.SharedKeys.v18315, maskMove71), (EN.Certificate.SharedKeys.v22290, maskMove72), (EN.Certificate.SharedKeys.v22413, maskMove73), (EN.Certificate.SharedKeys.v24373, maskMove74), (EN.Certificate.SharedKeys.v24132, maskMove75), (EN.Certificate.SharedKeys.v24175, maskMove76), (EN.Certificate.SharedKeys.v24525, maskMove77), (EN.Certificate.SharedKeys.v24811, maskMove78), (EN.Certificate.SharedKeys.v24525, maskMove79), (EN.Certificate.SharedKeys.v24811, maskMove80), (EN.Certificate.SharedKeys.v25094, maskMove81), (EN.Certificate.SharedKeys.v25339, maskMove82), (EN.Certificate.SharedKeys.v24578, maskMove83), (EN.Certificate.SharedKeys.v25210, maskMove84), (EN.Certificate.SharedKeys.v24950, maskMove85), (EN.Certificate.SharedKeys.v25408, maskMove86), (EN.Certificate.SharedKeys.v24950, maskMove87), (EN.Certificate.SharedKeys.v25408, maskMove88), (EN.Certificate.SharedKeys.v25467, maskMove89), (EN.Certificate.SharedKeys.v25570, maskMove90)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (431903) 16777216, #[(⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04755, maskMove58), (EN.Certificate.SharedKeys.v16398, maskMove91), (EN.Certificate.SharedKeys.v16744, maskMove60), (EN.Certificate.SharedKeys.v18019, maskMove92), (EN.Certificate.SharedKeys.v18155, maskMove62), (EN.Certificate.SharedKeys.v18019, maskMove93), (EN.Certificate.SharedKeys.v18155, maskMove64), (EN.Certificate.SharedKeys.v21927, maskMove94), (EN.Certificate.SharedKeys.v21989, maskMove66), (EN.Certificate.SharedKeys.v21692, maskMove95), (EN.Certificate.SharedKeys.v21715, maskMove68), (EN.Certificate.SharedKeys.v22190, maskMove96), (EN.Certificate.SharedKeys.v22290, maskMove70), (EN.Certificate.SharedKeys.v22190, maskMove97), (EN.Certificate.SharedKeys.v22290, maskMove72), (EN.Certificate.SharedKeys.v24325, maskMove98), (EN.Certificate.SharedKeys.v24373, maskMove74), (EN.Certificate.SharedKeys.v22079, maskMove99), (EN.Certificate.SharedKeys.v24175, maskMove76), (EN.Certificate.SharedKeys.v24756, maskMove100), (EN.Certificate.SharedKeys.v24811, maskMove78), (EN.Certificate.SharedKeys.v24756, maskMove101), (EN.Certificate.SharedKeys.v24811, maskMove80), (EN.Certificate.SharedKeys.v25310, maskMove102), (EN.Certificate.SharedKeys.v25339, maskMove82), (EN.Certificate.SharedKeys.v25164, maskMove103), (EN.Certificate.SharedKeys.v25210, maskMove84), (EN.Certificate.SharedKeys.v25372, maskMove104), (EN.Certificate.SharedKeys.v25408, maskMove86), (EN.Certificate.SharedKeys.v25372, maskMove105), (EN.Certificate.SharedKeys.v25408, maskMove88), (EN.Certificate.SharedKeys.v25512, maskMove106), (EN.Certificate.SharedKeys.v25570, maskMove90)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (846993) 33554432, #[(⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04754, maskMove107), (EN.Certificate.SharedKeys.v16701, maskMove108), (EN.Certificate.SharedKeys.v16797, maskMove61), (EN.Certificate.SharedKeys.v18019, maskMove92), (EN.Certificate.SharedKeys.v18155, maskMove62), (EN.Certificate.SharedKeys.v21643, maskMove109), (EN.Certificate.SharedKeys.v21667, maskMove65), (EN.Certificate.SharedKeys.v21927, maskMove94), (EN.Certificate.SharedKeys.v21989, maskMove66), (EN.Certificate.SharedKeys.v18224, maskMove110), (EN.Certificate.SharedKeys.v18315, maskMove69), (EN.Certificate.SharedKeys.v22190, maskMove96), (EN.Certificate.SharedKeys.v22290, maskMove70), (EN.Certificate.SharedKeys.v22335, maskMove111), (EN.Certificate.SharedKeys.v22413, maskMove73), (EN.Certificate.SharedKeys.v24325, maskMove98), (EN.Certificate.SharedKeys.v24373, maskMove74), (EN.Certificate.SharedKeys.v24488, maskMove112), (EN.Certificate.SharedKeys.v24525, maskMove77), (EN.Certificate.SharedKeys.v24756, maskMove100), (EN.Certificate.SharedKeys.v24811, maskMove78), (EN.Certificate.SharedKeys.v25055, maskMove113), (EN.Certificate.SharedKeys.v25094, maskMove81), (EN.Certificate.SharedKeys.v25310, maskMove102), (EN.Certificate.SharedKeys.v25339, maskMove82), (EN.Certificate.SharedKeys.v24895, maskMove114), (EN.Certificate.SharedKeys.v24950, maskMove85), (EN.Certificate.SharedKeys.v25372, maskMove104), (EN.Certificate.SharedKeys.v25408, maskMove86), (EN.Certificate.SharedKeys.v25438, maskMove115), (EN.Certificate.SharedKeys.v25467, maskMove89), (EN.Certificate.SharedKeys.v25512, maskMove106), (EN.Certificate.SharedKeys.v25570, maskMove90)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (846993) 33554432, #[(⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2991329) 67108864, #[(⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04753, maskMove58), (EN.Certificate.SharedKeys.v16729, maskMove116), (EN.Certificate.SharedKeys.v16821, maskMove67), (EN.Certificate.SharedKeys.v21692, maskMove95), (EN.Certificate.SharedKeys.v21715, maskMove68), (EN.Certificate.SharedKeys.v18224, maskMove110), (EN.Certificate.SharedKeys.v18315, maskMove69), (EN.Certificate.SharedKeys.v22190, maskMove96), (EN.Certificate.SharedKeys.v22290, maskMove70), (EN.Certificate.SharedKeys.v18224, maskMove117), (EN.Certificate.SharedKeys.v18315, maskMove71), (EN.Certificate.SharedKeys.v22190, maskMove97), (EN.Certificate.SharedKeys.v22290, maskMove72), (EN.Certificate.SharedKeys.v22335, maskMove111), (EN.Certificate.SharedKeys.v22413, maskMove73), (EN.Certificate.SharedKeys.v24325, maskMove98), (EN.Certificate.SharedKeys.v24373, maskMove74), (EN.Certificate.SharedKeys.v24549, maskMove118), (EN.Certificate.SharedKeys.v24578, maskMove83), (EN.Certificate.SharedKeys.v25164, maskMove103), (EN.Certificate.SharedKeys.v25210, maskMove84), (EN.Certificate.SharedKeys.v24895, maskMove114), (EN.Certificate.SharedKeys.v24950, maskMove85), (EN.Certificate.SharedKeys.v25372, maskMove104), (EN.Certificate.SharedKeys.v25408, maskMove86), (EN.Certificate.SharedKeys.v24895, maskMove119), (EN.Certificate.SharedKeys.v24950, maskMove87), (EN.Certificate.SharedKeys.v25372, maskMove105), (EN.Certificate.SharedKeys.v25408, maskMove88), (EN.Certificate.SharedKeys.v25438, maskMove115), (EN.Certificate.SharedKeys.v25467, maskMove89), (EN.Certificate.SharedKeys.v25512, maskMove106), (EN.Certificate.SharedKeys.v25570, maskMove90)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5304849) 67108864, #[(⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04752, maskMove58), (EN.Certificate.SharedKeys.v21752, maskMove120), (EN.Certificate.SharedKeys.v24132, maskMove75), (EN.Certificate.SharedKeys.v22079, maskMove99), (EN.Certificate.SharedKeys.v24175, maskMove76), (EN.Certificate.SharedKeys.v24488, maskMove112), (EN.Certificate.SharedKeys.v24525, maskMove77), (EN.Certificate.SharedKeys.v24756, maskMove100), (EN.Certificate.SharedKeys.v24811, maskMove78), (EN.Certificate.SharedKeys.v24488, maskMove121), (EN.Certificate.SharedKeys.v24525, maskMove79), (EN.Certificate.SharedKeys.v24756, maskMove101), (EN.Certificate.SharedKeys.v24811, maskMove80), (EN.Certificate.SharedKeys.v25055, maskMove113), (EN.Certificate.SharedKeys.v25094, maskMove81), (EN.Certificate.SharedKeys.v25310, maskMove102), (EN.Certificate.SharedKeys.v25339, maskMove82), (EN.Certificate.SharedKeys.v24549, maskMove118), (EN.Certificate.SharedKeys.v24578, maskMove83), (EN.Certificate.SharedKeys.v25164, maskMove103), (EN.Certificate.SharedKeys.v25210, maskMove84), (EN.Certificate.SharedKeys.v24895, maskMove114), (EN.Certificate.SharedKeys.v24950, maskMove85), (EN.Certificate.SharedKeys.v25372, maskMove104), (EN.Certificate.SharedKeys.v25408, maskMove86), (EN.Certificate.SharedKeys.v24895, maskMove119), (EN.Certificate.SharedKeys.v24950, maskMove87), (EN.Certificate.SharedKeys.v25372, maskMove105), (EN.Certificate.SharedKeys.v25408, maskMove88), (EN.Certificate.SharedKeys.v25438, maskMove115), (EN.Certificate.SharedKeys.v25467, maskMove89), (EN.Certificate.SharedKeys.v25512, maskMove106), (EN.Certificate.SharedKeys.v25570, maskMove90)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (306733) 16777216, #[(⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00359, maskMove122), (EN.Certificate.SharedKeys.v00921, maskMove26), (EN.Certificate.SharedKeys.v01495, maskMove123), (EN.Certificate.SharedKeys.v01573, maskMove124), (EN.Certificate.SharedKeys.v02320, maskMove125), (EN.Certificate.SharedKeys.v02447, maskMove126), (EN.Certificate.SharedKeys.v02836, maskMove127), (EN.Certificate.SharedKeys.v02955, maskMove128), (EN.Certificate.SharedKeys.v03388, maskMove129)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-382363) 67108864, #[(⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00350, maskMove122), (EN.Certificate.SharedKeys.v01883, maskMove130), (EN.Certificate.SharedKeys.v02447, maskMove126), (EN.Certificate.SharedKeys.v02582, maskMove131), (EN.Certificate.SharedKeys.v02836, maskMove127), (EN.Certificate.SharedKeys.v02658, maskMove132), (EN.Certificate.SharedKeys.v02955, maskMove128), (EN.Certificate.SharedKeys.v03142, maskMove133), (EN.Certificate.SharedKeys.v03388, maskMove129)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04048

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
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2095
  destination := 123
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 133399
  destination := 2859
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-162499) 67108864, #[(⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00355, maskMove0), (EN.Certificate.SharedKeys.v01157, maskMove1), (EN.Certificate.SharedKeys.v01495, maskMove2), (EN.Certificate.SharedKeys.v02081, maskMove3), (EN.Certificate.SharedKeys.v02320, maskMove4), (EN.Certificate.SharedKeys.v02582, maskMove5), (EN.Certificate.SharedKeys.v02836, maskMove6), (EN.Certificate.SharedKeys.v03142, maskMove7), (EN.Certificate.SharedKeys.v03388, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2220555) 67108864, #[(⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00352, maskMove0), (EN.Certificate.SharedKeys.v01199, maskMove9), (EN.Certificate.SharedKeys.v01573, maskMove10), (EN.Certificate.SharedKeys.v02081, maskMove3), (EN.Certificate.SharedKeys.v02320, maskMove4), (EN.Certificate.SharedKeys.v02658, maskMove11), (EN.Certificate.SharedKeys.v02955, maskMove12), (EN.Certificate.SharedKeys.v03142, maskMove7), (EN.Certificate.SharedKeys.v03388, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2005821) 67108864, #[(⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01878, maskMove13), (EN.Certificate.SharedKeys.v04763, maskMove14), (EN.Certificate.SharedKeys.v06092, maskMove15), (EN.Certificate.SharedKeys.v07108, maskMove16), (EN.Certificate.SharedKeys.v08682, maskMove17), (EN.Certificate.SharedKeys.v07141, maskMove18), (EN.Certificate.SharedKeys.v08696, maskMove19), (EN.Certificate.SharedKeys.v11957, maskMove20), (EN.Certificate.SharedKeys.v12047, maskMove21), (EN.Certificate.SharedKeys.v07232, maskMove22), (EN.Certificate.SharedKeys.v12347, maskMove23), (EN.Certificate.SharedKeys.v09819, maskMove24), (EN.Certificate.SharedKeys.v12606, maskMove25), (EN.Certificate.SharedKeys.v09917, maskMove26), (EN.Certificate.SharedKeys.v12684, maskMove27), (EN.Certificate.SharedKeys.v13074, maskMove28), (EN.Certificate.SharedKeys.v13335, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4777749) 67108864, #[(⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01883, maskMove13), (EN.Certificate.SharedKeys.v04507, maskMove30), (EN.Certificate.SharedKeys.v06092, maskMove15), (EN.Certificate.SharedKeys.v06232, maskMove31), (EN.Certificate.SharedKeys.v08682, maskMove17), (EN.Certificate.SharedKeys.v06253, maskMove32), (EN.Certificate.SharedKeys.v08696, maskMove19), (EN.Certificate.SharedKeys.v09114, maskMove33), (EN.Certificate.SharedKeys.v12047, maskMove21), (EN.Certificate.SharedKeys.v12297, maskMove34), (EN.Certificate.SharedKeys.v12347, maskMove23), (EN.Certificate.SharedKeys.v12527, maskMove35), (EN.Certificate.SharedKeys.v12606, maskMove25), (EN.Certificate.SharedKeys.v12555, maskMove36), (EN.Certificate.SharedKeys.v12684, maskMove27), (EN.Certificate.SharedKeys.v12976, maskMove37), (EN.Certificate.SharedKeys.v13335, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (475251) 67108864, #[(⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01877, maskMove13), (EN.Certificate.SharedKeys.v05091, maskMove38), (EN.Certificate.SharedKeys.v06232, maskMove31), (EN.Certificate.SharedKeys.v07108, maskMove16), (EN.Certificate.SharedKeys.v08682, maskMove17), (EN.Certificate.SharedKeys.v08559, maskMove39), (EN.Certificate.SharedKeys.v09114, maskMove33), (EN.Certificate.SharedKeys.v11957, maskMove20), (EN.Certificate.SharedKeys.v12047, maskMove21), (EN.Certificate.SharedKeys.v09519, maskMove40), (EN.Certificate.SharedKeys.v12527, maskMove35), (EN.Certificate.SharedKeys.v09819, maskMove24), (EN.Certificate.SharedKeys.v12606, maskMove25), (EN.Certificate.SharedKeys.v12765, maskMove41), (EN.Certificate.SharedKeys.v12976, maskMove37), (EN.Certificate.SharedKeys.v13074, maskMove28), (EN.Certificate.SharedKeys.v13335, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-665013) 67108864, #[(⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01876, maskMove13), (EN.Certificate.SharedKeys.v05189, maskMove42), (EN.Certificate.SharedKeys.v06253, maskMove32), (EN.Certificate.SharedKeys.v07141, maskMove18), (EN.Certificate.SharedKeys.v08696, maskMove19), (EN.Certificate.SharedKeys.v08559, maskMove39), (EN.Certificate.SharedKeys.v09114, maskMove33), (EN.Certificate.SharedKeys.v11957, maskMove20), (EN.Certificate.SharedKeys.v12047, maskMove21), (EN.Certificate.SharedKeys.v09547, maskMove43), (EN.Certificate.SharedKeys.v12555, maskMove36), (EN.Certificate.SharedKeys.v09917, maskMove26), (EN.Certificate.SharedKeys.v12684, maskMove27), (EN.Certificate.SharedKeys.v12765, maskMove41), (EN.Certificate.SharedKeys.v12976, maskMove37), (EN.Certificate.SharedKeys.v13074, maskMove28), (EN.Certificate.SharedKeys.v13335, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1151273) 16777216, #[(⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01875, maskMove13), (EN.Certificate.SharedKeys.v06042, maskMove44), (EN.Certificate.SharedKeys.v12297, maskMove34), (EN.Certificate.SharedKeys.v07232, maskMove22), (EN.Certificate.SharedKeys.v12347, maskMove23), (EN.Certificate.SharedKeys.v09519, maskMove40), (EN.Certificate.SharedKeys.v12527, maskMove35), (EN.Certificate.SharedKeys.v09819, maskMove24), (EN.Certificate.SharedKeys.v12606, maskMove25), (EN.Certificate.SharedKeys.v09547, maskMove43), (EN.Certificate.SharedKeys.v12555, maskMove36), (EN.Certificate.SharedKeys.v09917, maskMove26), (EN.Certificate.SharedKeys.v12684, maskMove27), (EN.Certificate.SharedKeys.v12765, maskMove41), (EN.Certificate.SharedKeys.v12976, maskMove37), (EN.Certificate.SharedKeys.v13074, maskMove28), (EN.Certificate.SharedKeys.v13335, maskMove29)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (125569) 16777216, #[(⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00921, maskMove45), (EN.Certificate.SharedKeys.v03845, maskMove46), (EN.Certificate.SharedKeys.v04140, maskMove47), (EN.Certificate.SharedKeys.v04163, maskMove48), (EN.Certificate.SharedKeys.v04654, maskMove49), (EN.Certificate.SharedKeys.v04861, maskMove50), (EN.Certificate.SharedKeys.v05701, maskMove51), (EN.Certificate.SharedKeys.v05749, maskMove52), (EN.Certificate.SharedKeys.v06870, maskMove53), (EN.Certificate.SharedKeys.v04869, maskMove54), (EN.Certificate.SharedKeys.v05713, maskMove55), (EN.Certificate.SharedKeys.v05753, maskMove56), (EN.Certificate.SharedKeys.v06876, maskMove57), (EN.Certificate.SharedKeys.v07338, maskMove58), (EN.Certificate.SharedKeys.v07925, maskMove59), (EN.Certificate.SharedKeys.v07957, maskMove60), (EN.Certificate.SharedKeys.v08170, maskMove61)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (343887) 16777216, #[(⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00909, maskMove45), (EN.Certificate.SharedKeys.v04762, maskMove62), (EN.Certificate.SharedKeys.v04861, maskMove50), (EN.Certificate.SharedKeys.v05500, maskMove63), (EN.Certificate.SharedKeys.v05701, maskMove51), (EN.Certificate.SharedKeys.v05549, maskMove64), (EN.Certificate.SharedKeys.v05749, maskMove52), (EN.Certificate.SharedKeys.v06670, maskMove65), (EN.Certificate.SharedKeys.v06870, maskMove53), (EN.Certificate.SharedKeys.v07228, maskMove66), (EN.Certificate.SharedKeys.v07338, maskMove58), (EN.Certificate.SharedKeys.v07725, maskMove67), (EN.Certificate.SharedKeys.v07925, maskMove59), (EN.Certificate.SharedKeys.v07757, maskMove68), (EN.Certificate.SharedKeys.v07957, maskMove60), (EN.Certificate.SharedKeys.v08080, maskMove69), (EN.Certificate.SharedKeys.v08170, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-657251) 33554432, #[(⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00916, maskMove45), (EN.Certificate.SharedKeys.v03981, maskMove70), (EN.Certificate.SharedKeys.v04140, maskMove47), (EN.Certificate.SharedKeys.v04573, maskMove71), (EN.Certificate.SharedKeys.v04654, maskMove49), (EN.Certificate.SharedKeys.v05500, maskMove63), (EN.Certificate.SharedKeys.v05701, maskMove51), (EN.Certificate.SharedKeys.v06670, maskMove65), (EN.Certificate.SharedKeys.v06870, maskMove53), (EN.Certificate.SharedKeys.v05512, maskMove72), (EN.Certificate.SharedKeys.v05713, maskMove55), (EN.Certificate.SharedKeys.v06676, maskMove73), (EN.Certificate.SharedKeys.v06876, maskMove57), (EN.Certificate.SharedKeys.v07725, maskMove67), (EN.Certificate.SharedKeys.v07925, maskMove59), (EN.Certificate.SharedKeys.v08080, maskMove69), (EN.Certificate.SharedKeys.v08170, maskMove61)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (727809) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00912, maskMove45), (EN.Certificate.SharedKeys.v04006, maskMove74), (EN.Certificate.SharedKeys.v04163, maskMove48), (EN.Certificate.SharedKeys.v04573, maskMove71), (EN.Certificate.SharedKeys.v04654, maskMove49), (EN.Certificate.SharedKeys.v05549, maskMove64), (EN.Certificate.SharedKeys.v05749, maskMove52), (EN.Certificate.SharedKeys.v06670, maskMove65), (EN.Certificate.SharedKeys.v06870, maskMove53), (EN.Certificate.SharedKeys.v05589, maskMove75), (EN.Certificate.SharedKeys.v05753, maskMove56), (EN.Certificate.SharedKeys.v06676, maskMove73), (EN.Certificate.SharedKeys.v06876, maskMove57), (EN.Certificate.SharedKeys.v07757, maskMove68), (EN.Certificate.SharedKeys.v07957, maskMove60), (EN.Certificate.SharedKeys.v08080, maskMove69), (EN.Certificate.SharedKeys.v08170, maskMove61)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3215541) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00908, maskMove45), (EN.Certificate.SharedKeys.v04796, maskMove76), (EN.Certificate.SharedKeys.v04869, maskMove54), (EN.Certificate.SharedKeys.v05512, maskMove72), (EN.Certificate.SharedKeys.v05713, maskMove55), (EN.Certificate.SharedKeys.v05589, maskMove75), (EN.Certificate.SharedKeys.v05753, maskMove56), (EN.Certificate.SharedKeys.v06676, maskMove73), (EN.Certificate.SharedKeys.v06876, maskMove57), (EN.Certificate.SharedKeys.v07228, maskMove66), (EN.Certificate.SharedKeys.v07338, maskMove58), (EN.Certificate.SharedKeys.v07725, maskMove67), (EN.Certificate.SharedKeys.v07925, maskMove59), (EN.Certificate.SharedKeys.v07757, maskMove68), (EN.Certificate.SharedKeys.v07957, maskMove60), (EN.Certificate.SharedKeys.v08080, maskMove69), (EN.Certificate.SharedKeys.v08170, maskMove61)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-207465) 8388608, #[(⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04763, maskMove77), (EN.Certificate.SharedKeys.v16187, maskMove78), (EN.Certificate.SharedKeys.v16745, maskMove79), (EN.Certificate.SharedKeys.v16792, maskMove80), (EN.Certificate.SharedKeys.v18156, maskMove81), (EN.Certificate.SharedKeys.v16798, maskMove82), (EN.Certificate.SharedKeys.v18158, maskMove83), (EN.Certificate.SharedKeys.v21668, maskMove84), (EN.Certificate.SharedKeys.v21991, maskMove85), (EN.Certificate.SharedKeys.v16817, maskMove86), (EN.Certificate.SharedKeys.v21709, maskMove87), (EN.Certificate.SharedKeys.v18300, maskMove88), (EN.Certificate.SharedKeys.v22273, maskMove89), (EN.Certificate.SharedKeys.v18316, maskMove90), (EN.Certificate.SharedKeys.v22291, maskMove91), (EN.Certificate.SharedKeys.v22406, maskMove92), (EN.Certificate.SharedKeys.v24374, maskMove93), (EN.Certificate.SharedKeys.v24134, maskMove94), (EN.Certificate.SharedKeys.v24179, maskMove95), (EN.Certificate.SharedKeys.v24518, maskMove96), (EN.Certificate.SharedKeys.v24812, maskMove97), (EN.Certificate.SharedKeys.v24526, maskMove98), (EN.Certificate.SharedKeys.v24813, maskMove99), (EN.Certificate.SharedKeys.v25095, maskMove100), (EN.Certificate.SharedKeys.v25340, maskMove101), (EN.Certificate.SharedKeys.v24572, maskMove102), (EN.Certificate.SharedKeys.v25202, maskMove103), (EN.Certificate.SharedKeys.v24942, maskMove104), (EN.Certificate.SharedKeys.v25399, maskMove105), (EN.Certificate.SharedKeys.v24951, maskMove106), (EN.Certificate.SharedKeys.v25409, maskMove107), (EN.Certificate.SharedKeys.v25459, maskMove108), (EN.Certificate.SharedKeys.v25571, maskMove109)]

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
  replayPatternAt 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (152851) 67108864, #[(⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04762, maskMove77), (EN.Certificate.SharedKeys.v16400, maskMove110), (EN.Certificate.SharedKeys.v16745, maskMove79), (EN.Certificate.SharedKeys.v18020, maskMove111), (EN.Certificate.SharedKeys.v18156, maskMove81), (EN.Certificate.SharedKeys.v18021, maskMove112), (EN.Certificate.SharedKeys.v18158, maskMove83), (EN.Certificate.SharedKeys.v21928, maskMove113), (EN.Certificate.SharedKeys.v21991, maskMove85), (EN.Certificate.SharedKeys.v21686, maskMove114), (EN.Certificate.SharedKeys.v21709, maskMove87), (EN.Certificate.SharedKeys.v22182, maskMove115), (EN.Certificate.SharedKeys.v22273, maskMove89), (EN.Certificate.SharedKeys.v22191, maskMove116), (EN.Certificate.SharedKeys.v22291, maskMove91), (EN.Certificate.SharedKeys.v24326, maskMove117), (EN.Certificate.SharedKeys.v24374, maskMove93), (EN.Certificate.SharedKeys.v22084, maskMove118), (EN.Certificate.SharedKeys.v24179, maskMove95), (EN.Certificate.SharedKeys.v24757, maskMove119), (EN.Certificate.SharedKeys.v24812, maskMove97), (EN.Certificate.SharedKeys.v24758, maskMove120), (EN.Certificate.SharedKeys.v24813, maskMove99), (EN.Certificate.SharedKeys.v25311, maskMove121), (EN.Certificate.SharedKeys.v25340, maskMove101), (EN.Certificate.SharedKeys.v25156, maskMove122), (EN.Certificate.SharedKeys.v25202, maskMove103), (EN.Certificate.SharedKeys.v25363, maskMove123), (EN.Certificate.SharedKeys.v25399, maskMove105), (EN.Certificate.SharedKeys.v25373, maskMove124), (EN.Certificate.SharedKeys.v25409, maskMove107), (EN.Certificate.SharedKeys.v25513, maskMove125), (EN.Certificate.SharedKeys.v25571, maskMove109)]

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
  replayPatternAt 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1088077) 67108864, #[(⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04761, maskMove77), (EN.Certificate.SharedKeys.v16695, maskMove126), (EN.Certificate.SharedKeys.v16792, maskMove80), (EN.Certificate.SharedKeys.v18020, maskMove111), (EN.Certificate.SharedKeys.v18156, maskMove81), (EN.Certificate.SharedKeys.v21644, maskMove127), (EN.Certificate.SharedKeys.v21668, maskMove84), (EN.Certificate.SharedKeys.v21928, maskMove113), (EN.Certificate.SharedKeys.v21991, maskMove85), (EN.Certificate.SharedKeys.v18217, maskMove128), (EN.Certificate.SharedKeys.v18300, maskMove88), (EN.Certificate.SharedKeys.v22182, maskMove115), (EN.Certificate.SharedKeys.v22273, maskMove89), (EN.Certificate.SharedKeys.v22328, maskMove129), (EN.Certificate.SharedKeys.v22406, maskMove92), (EN.Certificate.SharedKeys.v24326, maskMove117), (EN.Certificate.SharedKeys.v24374, maskMove93), (EN.Certificate.SharedKeys.v24481, maskMove130), (EN.Certificate.SharedKeys.v24518, maskMove96), (EN.Certificate.SharedKeys.v24757, maskMove119), (EN.Certificate.SharedKeys.v24812, maskMove97), (EN.Certificate.SharedKeys.v25056, maskMove131), (EN.Certificate.SharedKeys.v25095, maskMove100), (EN.Certificate.SharedKeys.v25311, maskMove121), (EN.Certificate.SharedKeys.v25340, maskMove101), (EN.Certificate.SharedKeys.v24887, maskMove132), (EN.Certificate.SharedKeys.v24942, maskMove104), (EN.Certificate.SharedKeys.v25363, maskMove123), (EN.Certificate.SharedKeys.v25399, maskMove105), (EN.Certificate.SharedKeys.v25430, maskMove133), (EN.Certificate.SharedKeys.v25459, maskMove108), (EN.Certificate.SharedKeys.v25513, maskMove125), (EN.Certificate.SharedKeys.v25571, maskMove109)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-19595) 33554432, #[(⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04760, maskMove77), (EN.Certificate.SharedKeys.v16702, maskMove134), (EN.Certificate.SharedKeys.v16798, maskMove82), (EN.Certificate.SharedKeys.v18021, maskMove112), (EN.Certificate.SharedKeys.v18158, maskMove83), (EN.Certificate.SharedKeys.v21644, maskMove127), (EN.Certificate.SharedKeys.v21668, maskMove84), (EN.Certificate.SharedKeys.v21928, maskMove113), (EN.Certificate.SharedKeys.v21991, maskMove85), (EN.Certificate.SharedKeys.v18225, maskMove135), (EN.Certificate.SharedKeys.v18316, maskMove90), (EN.Certificate.SharedKeys.v22191, maskMove116), (EN.Certificate.SharedKeys.v22291, maskMove91), (EN.Certificate.SharedKeys.v22328, maskMove129), (EN.Certificate.SharedKeys.v22406, maskMove92), (EN.Certificate.SharedKeys.v24326, maskMove117), (EN.Certificate.SharedKeys.v24374, maskMove93), (EN.Certificate.SharedKeys.v24490, maskMove136), (EN.Certificate.SharedKeys.v24526, maskMove98), (EN.Certificate.SharedKeys.v24758, maskMove120), (EN.Certificate.SharedKeys.v24813, maskMove99), (EN.Certificate.SharedKeys.v25056, maskMove131), (EN.Certificate.SharedKeys.v25095, maskMove100), (EN.Certificate.SharedKeys.v25311, maskMove121), (EN.Certificate.SharedKeys.v25340, maskMove101), (EN.Certificate.SharedKeys.v24896, maskMove137), (EN.Certificate.SharedKeys.v24951, maskMove106), (EN.Certificate.SharedKeys.v25373, maskMove124), (EN.Certificate.SharedKeys.v25409, maskMove107), (EN.Certificate.SharedKeys.v25430, maskMove133), (EN.Certificate.SharedKeys.v25459, maskMove108), (EN.Certificate.SharedKeys.v25513, maskMove125), (EN.Certificate.SharedKeys.v25571, maskMove109)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2053931) 67108864, #[(⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04759, maskMove0), (EN.Certificate.SharedKeys.v16724, maskMove1), (EN.Certificate.SharedKeys.v16817, maskMove2), (EN.Certificate.SharedKeys.v21686, maskMove3), (EN.Certificate.SharedKeys.v21709, maskMove4), (EN.Certificate.SharedKeys.v18217, maskMove5), (EN.Certificate.SharedKeys.v18300, maskMove6), (EN.Certificate.SharedKeys.v22182, maskMove7), (EN.Certificate.SharedKeys.v22273, maskMove8), (EN.Certificate.SharedKeys.v18225, maskMove9), (EN.Certificate.SharedKeys.v18316, maskMove10), (EN.Certificate.SharedKeys.v22191, maskMove11), (EN.Certificate.SharedKeys.v22291, maskMove12), (EN.Certificate.SharedKeys.v22328, maskMove13), (EN.Certificate.SharedKeys.v22406, maskMove14), (EN.Certificate.SharedKeys.v24326, maskMove15), (EN.Certificate.SharedKeys.v24374, maskMove16), (EN.Certificate.SharedKeys.v24545, maskMove17), (EN.Certificate.SharedKeys.v24572, maskMove18), (EN.Certificate.SharedKeys.v25156, maskMove19), (EN.Certificate.SharedKeys.v25202, maskMove20), (EN.Certificate.SharedKeys.v24887, maskMove21), (EN.Certificate.SharedKeys.v24942, maskMove22), (EN.Certificate.SharedKeys.v25363, maskMove23), (EN.Certificate.SharedKeys.v25399, maskMove24), (EN.Certificate.SharedKeys.v24896, maskMove25), (EN.Certificate.SharedKeys.v24951, maskMove26), (EN.Certificate.SharedKeys.v25373, maskMove27), (EN.Certificate.SharedKeys.v25409, maskMove28), (EN.Certificate.SharedKeys.v25430, maskMove29), (EN.Certificate.SharedKeys.v25459, maskMove30), (EN.Certificate.SharedKeys.v25513, maskMove31), (EN.Certificate.SharedKeys.v25571, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4479981) 67108864, #[(⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04758, maskMove0), (EN.Certificate.SharedKeys.v21756, maskMove33), (EN.Certificate.SharedKeys.v24134, maskMove34), (EN.Certificate.SharedKeys.v22084, maskMove35), (EN.Certificate.SharedKeys.v24179, maskMove36), (EN.Certificate.SharedKeys.v24481, maskMove37), (EN.Certificate.SharedKeys.v24518, maskMove38), (EN.Certificate.SharedKeys.v24757, maskMove39), (EN.Certificate.SharedKeys.v24812, maskMove40), (EN.Certificate.SharedKeys.v24490, maskMove41), (EN.Certificate.SharedKeys.v24526, maskMove42), (EN.Certificate.SharedKeys.v24758, maskMove43), (EN.Certificate.SharedKeys.v24813, maskMove44), (EN.Certificate.SharedKeys.v25056, maskMove45), (EN.Certificate.SharedKeys.v25095, maskMove46), (EN.Certificate.SharedKeys.v25311, maskMove47), (EN.Certificate.SharedKeys.v25340, maskMove48), (EN.Certificate.SharedKeys.v24545, maskMove17), (EN.Certificate.SharedKeys.v24572, maskMove18), (EN.Certificate.SharedKeys.v25156, maskMove19), (EN.Certificate.SharedKeys.v25202, maskMove20), (EN.Certificate.SharedKeys.v24887, maskMove21), (EN.Certificate.SharedKeys.v24942, maskMove22), (EN.Certificate.SharedKeys.v25363, maskMove23), (EN.Certificate.SharedKeys.v25399, maskMove24), (EN.Certificate.SharedKeys.v24896, maskMove25), (EN.Certificate.SharedKeys.v24951, maskMove26), (EN.Certificate.SharedKeys.v25373, maskMove27), (EN.Certificate.SharedKeys.v25409, maskMove28), (EN.Certificate.SharedKeys.v25430, maskMove29), (EN.Certificate.SharedKeys.v25459, maskMove30), (EN.Certificate.SharedKeys.v25513, maskMove31), (EN.Certificate.SharedKeys.v25571, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (153213) 16777216, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00966, maskMove49), (EN.Certificate.SharedKeys.v03861, maskMove50), (EN.Certificate.SharedKeys.v04187, maskMove51), (EN.Certificate.SharedKeys.v04187, maskMove52), (EN.Certificate.SharedKeys.v04675, maskMove53), (EN.Certificate.SharedKeys.v04869, maskMove54), (EN.Certificate.SharedKeys.v05753, maskMove55), (EN.Certificate.SharedKeys.v05753, maskMove56), (EN.Certificate.SharedKeys.v06917, maskMove57), (EN.Certificate.SharedKeys.v04872, maskMove58), (EN.Certificate.SharedKeys.v05755, maskMove59), (EN.Certificate.SharedKeys.v05755, maskMove60), (EN.Certificate.SharedKeys.v06918, maskMove61), (EN.Certificate.SharedKeys.v07363, maskMove62), (EN.Certificate.SharedKeys.v07989, maskMove63), (EN.Certificate.SharedKeys.v07989, maskMove64), (EN.Certificate.SharedKeys.v08204, maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1227409) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00959, maskMove49), (EN.Certificate.SharedKeys.v04768, maskMove66), (EN.Certificate.SharedKeys.v04872, maskMove58), (EN.Certificate.SharedKeys.v05556, maskMove67), (EN.Certificate.SharedKeys.v05755, maskMove59), (EN.Certificate.SharedKeys.v05556, maskMove68), (EN.Certificate.SharedKeys.v05755, maskMove60), (EN.Certificate.SharedKeys.v06718, maskMove69), (EN.Certificate.SharedKeys.v06918, maskMove61), (EN.Certificate.SharedKeys.v07253, maskMove70), (EN.Certificate.SharedKeys.v07363, maskMove62), (EN.Certificate.SharedKeys.v07789, maskMove71), (EN.Certificate.SharedKeys.v07989, maskMove63), (EN.Certificate.SharedKeys.v07789, maskMove72), (EN.Certificate.SharedKeys.v07989, maskMove64), (EN.Certificate.SharedKeys.v08114, maskMove73), (EN.Certificate.SharedKeys.v08204, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-6101) 4194304, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00962, maskMove74), (EN.Certificate.SharedKeys.v04031, maskMove75), (EN.Certificate.SharedKeys.v04187, maskMove51), (EN.Certificate.SharedKeys.v04603, maskMove76), (EN.Certificate.SharedKeys.v04675, maskMove53), (EN.Certificate.SharedKeys.v05554, maskMove77), (EN.Certificate.SharedKeys.v05753, maskMove55), (EN.Certificate.SharedKeys.v06717, maskMove78), (EN.Certificate.SharedKeys.v06917, maskMove57), (EN.Certificate.SharedKeys.v05556, maskMove67), (EN.Certificate.SharedKeys.v05755, maskMove59), (EN.Certificate.SharedKeys.v06718, maskMove69), (EN.Certificate.SharedKeys.v06918, maskMove61), (EN.Certificate.SharedKeys.v07789, maskMove71), (EN.Certificate.SharedKeys.v07989, maskMove63), (EN.Certificate.SharedKeys.v08114, maskMove73), (EN.Certificate.SharedKeys.v08204, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6101) 4194304, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3435697) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00960, maskMove49), (EN.Certificate.SharedKeys.v04765, maskMove79), (EN.Certificate.SharedKeys.v04869, maskMove54), (EN.Certificate.SharedKeys.v05554, maskMove77), (EN.Certificate.SharedKeys.v05753, maskMove55), (EN.Certificate.SharedKeys.v05554, maskMove80), (EN.Certificate.SharedKeys.v05753, maskMove56), (EN.Certificate.SharedKeys.v06717, maskMove78), (EN.Certificate.SharedKeys.v06917, maskMove57), (EN.Certificate.SharedKeys.v07253, maskMove70), (EN.Certificate.SharedKeys.v07363, maskMove62), (EN.Certificate.SharedKeys.v07789, maskMove71), (EN.Certificate.SharedKeys.v07989, maskMove63), (EN.Certificate.SharedKeys.v07789, maskMove72), (EN.Certificate.SharedKeys.v07989, maskMove64), (EN.Certificate.SharedKeys.v08114, maskMove73), (EN.Certificate.SharedKeys.v08204, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-393273) 16777216, #[(⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04769, maskMove0), (EN.Certificate.SharedKeys.v16188, maskMove81), (EN.Certificate.SharedKeys.v16747, maskMove82), (EN.Certificate.SharedKeys.v16799, maskMove83), (EN.Certificate.SharedKeys.v18159, maskMove84), (EN.Certificate.SharedKeys.v16799, maskMove85), (EN.Certificate.SharedKeys.v18159, maskMove86), (EN.Certificate.SharedKeys.v21669, maskMove87), (EN.Certificate.SharedKeys.v21992, maskMove88), (EN.Certificate.SharedKeys.v16823, maskMove2), (EN.Certificate.SharedKeys.v21717, maskMove4), (EN.Certificate.SharedKeys.v18317, maskMove6), (EN.Certificate.SharedKeys.v22292, maskMove8), (EN.Certificate.SharedKeys.v18317, maskMove10), (EN.Certificate.SharedKeys.v22292, maskMove12), (EN.Certificate.SharedKeys.v22414, maskMove14), (EN.Certificate.SharedKeys.v24375, maskMove16), (EN.Certificate.SharedKeys.v24134, maskMove89), (EN.Certificate.SharedKeys.v24180, maskMove36), (EN.Certificate.SharedKeys.v24526, maskMove38), (EN.Certificate.SharedKeys.v24814, maskMove40), (EN.Certificate.SharedKeys.v24526, maskMove90), (EN.Certificate.SharedKeys.v24814, maskMove44), (EN.Certificate.SharedKeys.v25096, maskMove46), (EN.Certificate.SharedKeys.v25341, maskMove48), (EN.Certificate.SharedKeys.v24579, maskMove18), (EN.Certificate.SharedKeys.v25211, maskMove20), (EN.Certificate.SharedKeys.v24952, maskMove22), (EN.Certificate.SharedKeys.v25410, maskMove24), (EN.Certificate.SharedKeys.v24952, maskMove26), (EN.Certificate.SharedKeys.v25410, maskMove28), (EN.Certificate.SharedKeys.v25468, maskMove30), (EN.Certificate.SharedKeys.v25572, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1136407) 67108864, #[(⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04768, maskMove0), (EN.Certificate.SharedKeys.v16401, maskMove91), (EN.Certificate.SharedKeys.v16747, maskMove82), (EN.Certificate.SharedKeys.v18022, maskMove92), (EN.Certificate.SharedKeys.v18159, maskMove84), (EN.Certificate.SharedKeys.v18022, maskMove93), (EN.Certificate.SharedKeys.v18159, maskMove86), (EN.Certificate.SharedKeys.v21929, maskMove94), (EN.Certificate.SharedKeys.v21992, maskMove88), (EN.Certificate.SharedKeys.v21693, maskMove3), (EN.Certificate.SharedKeys.v21717, maskMove4), (EN.Certificate.SharedKeys.v22192, maskMove7), (EN.Certificate.SharedKeys.v22292, maskMove8), (EN.Certificate.SharedKeys.v22192, maskMove11), (EN.Certificate.SharedKeys.v22292, maskMove12), (EN.Certificate.SharedKeys.v24327, maskMove15), (EN.Certificate.SharedKeys.v24375, maskMove16), (EN.Certificate.SharedKeys.v22082, maskMove35), (EN.Certificate.SharedKeys.v24180, maskMove36), (EN.Certificate.SharedKeys.v24759, maskMove39), (EN.Certificate.SharedKeys.v24814, maskMove40), (EN.Certificate.SharedKeys.v24759, maskMove43), (EN.Certificate.SharedKeys.v24814, maskMove44), (EN.Certificate.SharedKeys.v25312, maskMove47), (EN.Certificate.SharedKeys.v25341, maskMove48), (EN.Certificate.SharedKeys.v25165, maskMove19), (EN.Certificate.SharedKeys.v25211, maskMove20), (EN.Certificate.SharedKeys.v25374, maskMove23), (EN.Certificate.SharedKeys.v25410, maskMove24), (EN.Certificate.SharedKeys.v25374, maskMove27), (EN.Certificate.SharedKeys.v25410, maskMove28), (EN.Certificate.SharedKeys.v25514, maskMove31), (EN.Certificate.SharedKeys.v25572, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (340627) 16777216, #[(⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04767, maskMove95), (EN.Certificate.SharedKeys.v16703, maskMove96), (EN.Certificate.SharedKeys.v16799, maskMove83), (EN.Certificate.SharedKeys.v18022, maskMove92), (EN.Certificate.SharedKeys.v18159, maskMove84), (EN.Certificate.SharedKeys.v21645, maskMove97), (EN.Certificate.SharedKeys.v21669, maskMove87), (EN.Certificate.SharedKeys.v21929, maskMove94), (EN.Certificate.SharedKeys.v21992, maskMove88), (EN.Certificate.SharedKeys.v18226, maskMove5), (EN.Certificate.SharedKeys.v18317, maskMove6), (EN.Certificate.SharedKeys.v22192, maskMove7), (EN.Certificate.SharedKeys.v22292, maskMove8), (EN.Certificate.SharedKeys.v22336, maskMove13), (EN.Certificate.SharedKeys.v22414, maskMove14), (EN.Certificate.SharedKeys.v24327, maskMove15), (EN.Certificate.SharedKeys.v24375, maskMove16), (EN.Certificate.SharedKeys.v24489, maskMove37), (EN.Certificate.SharedKeys.v24526, maskMove38), (EN.Certificate.SharedKeys.v24759, maskMove39), (EN.Certificate.SharedKeys.v24814, maskMove40), (EN.Certificate.SharedKeys.v25057, maskMove45), (EN.Certificate.SharedKeys.v25096, maskMove46), (EN.Certificate.SharedKeys.v25312, maskMove47), (EN.Certificate.SharedKeys.v25341, maskMove48), (EN.Certificate.SharedKeys.v24897, maskMove21), (EN.Certificate.SharedKeys.v24952, maskMove22), (EN.Certificate.SharedKeys.v25374, maskMove23), (EN.Certificate.SharedKeys.v25410, maskMove24), (EN.Certificate.SharedKeys.v25439, maskMove29), (EN.Certificate.SharedKeys.v25468, maskMove30), (EN.Certificate.SharedKeys.v25514, maskMove31), (EN.Certificate.SharedKeys.v25572, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (340627) 16777216, #[(⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2146013) 33554432, #[(⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04766, maskMove0), (EN.Certificate.SharedKeys.v16730, maskMove1), (EN.Certificate.SharedKeys.v16823, maskMove2), (EN.Certificate.SharedKeys.v21693, maskMove3), (EN.Certificate.SharedKeys.v21717, maskMove4), (EN.Certificate.SharedKeys.v18226, maskMove5), (EN.Certificate.SharedKeys.v18317, maskMove6), (EN.Certificate.SharedKeys.v22192, maskMove7), (EN.Certificate.SharedKeys.v22292, maskMove8), (EN.Certificate.SharedKeys.v18226, maskMove9), (EN.Certificate.SharedKeys.v18317, maskMove10), (EN.Certificate.SharedKeys.v22192, maskMove11), (EN.Certificate.SharedKeys.v22292, maskMove12), (EN.Certificate.SharedKeys.v22336, maskMove13), (EN.Certificate.SharedKeys.v22414, maskMove14), (EN.Certificate.SharedKeys.v24327, maskMove15), (EN.Certificate.SharedKeys.v24375, maskMove16), (EN.Certificate.SharedKeys.v24550, maskMove98), (EN.Certificate.SharedKeys.v24579, maskMove18), (EN.Certificate.SharedKeys.v25165, maskMove19), (EN.Certificate.SharedKeys.v25211, maskMove20), (EN.Certificate.SharedKeys.v24897, maskMove21), (EN.Certificate.SharedKeys.v24952, maskMove22), (EN.Certificate.SharedKeys.v25374, maskMove23), (EN.Certificate.SharedKeys.v25410, maskMove24), (EN.Certificate.SharedKeys.v24897, maskMove25), (EN.Certificate.SharedKeys.v24952, maskMove26), (EN.Certificate.SharedKeys.v25374, maskMove27), (EN.Certificate.SharedKeys.v25410, maskMove28), (EN.Certificate.SharedKeys.v25439, maskMove29), (EN.Certificate.SharedKeys.v25468, maskMove30), (EN.Certificate.SharedKeys.v25514, maskMove31), (EN.Certificate.SharedKeys.v25572, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3877305) 67108864, #[(⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04765, maskMove0), (EN.Certificate.SharedKeys.v21754, maskMove33), (EN.Certificate.SharedKeys.v24134, maskMove89), (EN.Certificate.SharedKeys.v22082, maskMove35), (EN.Certificate.SharedKeys.v24180, maskMove36), (EN.Certificate.SharedKeys.v24489, maskMove37), (EN.Certificate.SharedKeys.v24526, maskMove38), (EN.Certificate.SharedKeys.v24759, maskMove39), (EN.Certificate.SharedKeys.v24814, maskMove40), (EN.Certificate.SharedKeys.v24489, maskMove41), (EN.Certificate.SharedKeys.v24526, maskMove90), (EN.Certificate.SharedKeys.v24759, maskMove43), (EN.Certificate.SharedKeys.v24814, maskMove44), (EN.Certificate.SharedKeys.v25057, maskMove45), (EN.Certificate.SharedKeys.v25096, maskMove46), (EN.Certificate.SharedKeys.v25312, maskMove47), (EN.Certificate.SharedKeys.v25341, maskMove48), (EN.Certificate.SharedKeys.v24550, maskMove98), (EN.Certificate.SharedKeys.v24579, maskMove18), (EN.Certificate.SharedKeys.v25165, maskMove19), (EN.Certificate.SharedKeys.v25211, maskMove20), (EN.Certificate.SharedKeys.v24897, maskMove21), (EN.Certificate.SharedKeys.v24952, maskMove22), (EN.Certificate.SharedKeys.v25374, maskMove23), (EN.Certificate.SharedKeys.v25410, maskMove24), (EN.Certificate.SharedKeys.v24897, maskMove25), (EN.Certificate.SharedKeys.v24952, maskMove26), (EN.Certificate.SharedKeys.v25374, maskMove27), (EN.Certificate.SharedKeys.v25410, maskMove28), (EN.Certificate.SharedKeys.v25439, maskMove29), (EN.Certificate.SharedKeys.v25468, maskMove30), (EN.Certificate.SharedKeys.v25514, maskMove31), (EN.Certificate.SharedKeys.v25572, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-87061) 8388608, #[(⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01858, maskMove99), (EN.Certificate.SharedKeys.v04775, maskMove100), (EN.Certificate.SharedKeys.v06085, maskMove101), (EN.Certificate.SharedKeys.v07154, maskMove102), (EN.Certificate.SharedKeys.v08675, maskMove103), (EN.Certificate.SharedKeys.v07154, maskMove104), (EN.Certificate.SharedKeys.v08675, maskMove105), (EN.Certificate.SharedKeys.v11951, maskMove106), (EN.Certificate.SharedKeys.v12034, maskMove107), (EN.Certificate.SharedKeys.v07262, maskMove108), (EN.Certificate.SharedKeys.v12400, maskMove109), (EN.Certificate.SharedKeys.v09945, maskMove110), (EN.Certificate.SharedKeys.v12709, maskMove111), (EN.Certificate.SharedKeys.v09945, maskMove112), (EN.Certificate.SharedKeys.v12709, maskMove113), (EN.Certificate.SharedKeys.v13120, maskMove114), (EN.Certificate.SharedKeys.v13328, maskMove115)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1921885) 33554432, #[(⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01862, maskMove99), (EN.Certificate.SharedKeys.v04501, maskMove116), (EN.Certificate.SharedKeys.v06085, maskMove101), (EN.Certificate.SharedKeys.v06225, maskMove117), (EN.Certificate.SharedKeys.v08675, maskMove103), (EN.Certificate.SharedKeys.v06225, maskMove118), (EN.Certificate.SharedKeys.v08675, maskMove105), (EN.Certificate.SharedKeys.v09102, maskMove119), (EN.Certificate.SharedKeys.v12034, maskMove107), (EN.Certificate.SharedKeys.v12295, maskMove120), (EN.Certificate.SharedKeys.v12400, maskMove109), (EN.Certificate.SharedKeys.v12552, maskMove121), (EN.Certificate.SharedKeys.v12709, maskMove111), (EN.Certificate.SharedKeys.v12552, maskMove122), (EN.Certificate.SharedKeys.v12709, maskMove113), (EN.Certificate.SharedKeys.v12969, maskMove123), (EN.Certificate.SharedKeys.v13328, maskMove115)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-27869) 4194304, #[(⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01857, maskMove124), (EN.Certificate.SharedKeys.v05182, maskMove125), (EN.Certificate.SharedKeys.v06225, maskMove117), (EN.Certificate.SharedKeys.v07154, maskMove102), (EN.Certificate.SharedKeys.v08675, maskMove103), (EN.Certificate.SharedKeys.v08547, maskMove126), (EN.Certificate.SharedKeys.v09102, maskMove119), (EN.Certificate.SharedKeys.v11951, maskMove106), (EN.Certificate.SharedKeys.v12034, maskMove107), (EN.Certificate.SharedKeys.v09573, maskMove127), (EN.Certificate.SharedKeys.v12552, maskMove121), (EN.Certificate.SharedKeys.v09945, maskMove110), (EN.Certificate.SharedKeys.v12709, maskMove111), (EN.Certificate.SharedKeys.v12811, maskMove128), (EN.Certificate.SharedKeys.v12969, maskMove123), (EN.Certificate.SharedKeys.v13120, maskMove114), (EN.Certificate.SharedKeys.v13328, maskMove115)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04080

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
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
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
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-27869) 4194304, #[(⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01857, maskMove0), (EN.Certificate.SharedKeys.v05182, maskMove1), (EN.Certificate.SharedKeys.v06225, maskMove2), (EN.Certificate.SharedKeys.v07154, maskMove3), (EN.Certificate.SharedKeys.v08675, maskMove4), (EN.Certificate.SharedKeys.v08547, maskMove5), (EN.Certificate.SharedKeys.v09102, maskMove6), (EN.Certificate.SharedKeys.v11951, maskMove7), (EN.Certificate.SharedKeys.v12034, maskMove8), (EN.Certificate.SharedKeys.v09573, maskMove9), (EN.Certificate.SharedKeys.v12552, maskMove10), (EN.Certificate.SharedKeys.v09945, maskMove11), (EN.Certificate.SharedKeys.v12709, maskMove12), (EN.Certificate.SharedKeys.v12811, maskMove13), (EN.Certificate.SharedKeys.v12969, maskMove14), (EN.Certificate.SharedKeys.v13120, maskMove15), (EN.Certificate.SharedKeys.v13328, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2810809) 33554432, #[(⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01856, maskMove17), (EN.Certificate.SharedKeys.v05991, maskMove18), (EN.Certificate.SharedKeys.v12295, maskMove19), (EN.Certificate.SharedKeys.v07262, maskMove20), (EN.Certificate.SharedKeys.v12400, maskMove21), (EN.Certificate.SharedKeys.v09573, maskMove9), (EN.Certificate.SharedKeys.v12552, maskMove10), (EN.Certificate.SharedKeys.v09945, maskMove11), (EN.Certificate.SharedKeys.v12709, maskMove12), (EN.Certificate.SharedKeys.v09573, maskMove22), (EN.Certificate.SharedKeys.v12552, maskMove23), (EN.Certificate.SharedKeys.v09945, maskMove24), (EN.Certificate.SharedKeys.v12709, maskMove25), (EN.Certificate.SharedKeys.v12811, maskMove13), (EN.Certificate.SharedKeys.v12969, maskMove14), (EN.Certificate.SharedKeys.v13120, maskMove15), (EN.Certificate.SharedKeys.v13328, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-347801) 67108864, #[(⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04775, maskMove26), (EN.Certificate.SharedKeys.v16189, maskMove27), (EN.Certificate.SharedKeys.v16749, maskMove28), (EN.Certificate.SharedKeys.v16801, maskMove29), (EN.Certificate.SharedKeys.v18161, maskMove30), (EN.Certificate.SharedKeys.v16801, maskMove31), (EN.Certificate.SharedKeys.v18161, maskMove32), (EN.Certificate.SharedKeys.v21670, maskMove33), (EN.Certificate.SharedKeys.v21994, maskMove34), (EN.Certificate.SharedKeys.v16824, maskMove35), (EN.Certificate.SharedKeys.v21720, maskMove36), (EN.Certificate.SharedKeys.v18321, maskMove37), (EN.Certificate.SharedKeys.v22297, maskMove38), (EN.Certificate.SharedKeys.v18321, maskMove39), (EN.Certificate.SharedKeys.v22297, maskMove40), (EN.Certificate.SharedKeys.v22416, maskMove41), (EN.Certificate.SharedKeys.v24379, maskMove42), (EN.Certificate.SharedKeys.v24133, maskMove43), (EN.Certificate.SharedKeys.v24177, maskMove44), (EN.Certificate.SharedKeys.v24529, maskMove45), (EN.Certificate.SharedKeys.v24818, maskMove46), (EN.Certificate.SharedKeys.v24529, maskMove47), (EN.Certificate.SharedKeys.v24818, maskMove48), (EN.Certificate.SharedKeys.v25099, maskMove49), (EN.Certificate.SharedKeys.v25345, maskMove50), (EN.Certificate.SharedKeys.v24582, maskMove51), (EN.Certificate.SharedKeys.v25216, maskMove52), (EN.Certificate.SharedKeys.v24957, maskMove53), (EN.Certificate.SharedKeys.v25415, maskMove54), (EN.Certificate.SharedKeys.v24957, maskMove55), (EN.Certificate.SharedKeys.v25415, maskMove56), (EN.Certificate.SharedKeys.v25471, maskMove57), (EN.Certificate.SharedKeys.v25573, maskMove58)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-331937) 16777216, #[(⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04774, maskMove26), (EN.Certificate.SharedKeys.v16399, maskMove59), (EN.Certificate.SharedKeys.v16749, maskMove28), (EN.Certificate.SharedKeys.v18024, maskMove60), (EN.Certificate.SharedKeys.v18161, maskMove30), (EN.Certificate.SharedKeys.v18024, maskMove61), (EN.Certificate.SharedKeys.v18161, maskMove32), (EN.Certificate.SharedKeys.v21931, maskMove62), (EN.Certificate.SharedKeys.v21994, maskMove34), (EN.Certificate.SharedKeys.v21695, maskMove63), (EN.Certificate.SharedKeys.v21720, maskMove36), (EN.Certificate.SharedKeys.v22197, maskMove64), (EN.Certificate.SharedKeys.v22297, maskMove38), (EN.Certificate.SharedKeys.v22197, maskMove65), (EN.Certificate.SharedKeys.v22297, maskMove40), (EN.Certificate.SharedKeys.v24331, maskMove66), (EN.Certificate.SharedKeys.v24379, maskMove42), (EN.Certificate.SharedKeys.v22081, maskMove67), (EN.Certificate.SharedKeys.v24177, maskMove44), (EN.Certificate.SharedKeys.v24763, maskMove68), (EN.Certificate.SharedKeys.v24818, maskMove46), (EN.Certificate.SharedKeys.v24763, maskMove69), (EN.Certificate.SharedKeys.v24818, maskMove48), (EN.Certificate.SharedKeys.v25316, maskMove70), (EN.Certificate.SharedKeys.v25345, maskMove50), (EN.Certificate.SharedKeys.v25170, maskMove71), (EN.Certificate.SharedKeys.v25216, maskMove52), (EN.Certificate.SharedKeys.v25379, maskMove72), (EN.Certificate.SharedKeys.v25415, maskMove54), (EN.Certificate.SharedKeys.v25379, maskMove73), (EN.Certificate.SharedKeys.v25415, maskMove56), (EN.Certificate.SharedKeys.v25515, maskMove74), (EN.Certificate.SharedKeys.v25573, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-7877) 2097152, #[(⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04773, maskMove75), (EN.Certificate.SharedKeys.v16706, maskMove76), (EN.Certificate.SharedKeys.v16801, maskMove29), (EN.Certificate.SharedKeys.v18024, maskMove60), (EN.Certificate.SharedKeys.v18161, maskMove30), (EN.Certificate.SharedKeys.v21646, maskMove77), (EN.Certificate.SharedKeys.v21670, maskMove33), (EN.Certificate.SharedKeys.v21931, maskMove62), (EN.Certificate.SharedKeys.v21994, maskMove34), (EN.Certificate.SharedKeys.v18230, maskMove78), (EN.Certificate.SharedKeys.v18321, maskMove37), (EN.Certificate.SharedKeys.v22197, maskMove64), (EN.Certificate.SharedKeys.v22297, maskMove38), (EN.Certificate.SharedKeys.v22338, maskMove79), (EN.Certificate.SharedKeys.v22416, maskMove41), (EN.Certificate.SharedKeys.v24331, maskMove66), (EN.Certificate.SharedKeys.v24379, maskMove42), (EN.Certificate.SharedKeys.v24494, maskMove80), (EN.Certificate.SharedKeys.v24529, maskMove45), (EN.Certificate.SharedKeys.v24763, maskMove68), (EN.Certificate.SharedKeys.v24818, maskMove46), (EN.Certificate.SharedKeys.v25060, maskMove81), (EN.Certificate.SharedKeys.v25099, maskMove49), (EN.Certificate.SharedKeys.v25316, maskMove70), (EN.Certificate.SharedKeys.v25345, maskMove50), (EN.Certificate.SharedKeys.v24902, maskMove82), (EN.Certificate.SharedKeys.v24957, maskMove53), (EN.Certificate.SharedKeys.v25379, maskMove72), (EN.Certificate.SharedKeys.v25415, maskMove54), (EN.Certificate.SharedKeys.v25442, maskMove83), (EN.Certificate.SharedKeys.v25471, maskMove57), (EN.Certificate.SharedKeys.v25515, maskMove74), (EN.Certificate.SharedKeys.v25573, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-7877) 2097152, #[(⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1311727) 33554432, #[(⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04772, maskMove26), (EN.Certificate.SharedKeys.v16731, maskMove84), (EN.Certificate.SharedKeys.v16824, maskMove35), (EN.Certificate.SharedKeys.v21695, maskMove63), (EN.Certificate.SharedKeys.v21720, maskMove36), (EN.Certificate.SharedKeys.v18230, maskMove78), (EN.Certificate.SharedKeys.v18321, maskMove37), (EN.Certificate.SharedKeys.v22197, maskMove64), (EN.Certificate.SharedKeys.v22297, maskMove38), (EN.Certificate.SharedKeys.v18230, maskMove85), (EN.Certificate.SharedKeys.v18321, maskMove39), (EN.Certificate.SharedKeys.v22197, maskMove65), (EN.Certificate.SharedKeys.v22297, maskMove40), (EN.Certificate.SharedKeys.v22338, maskMove79), (EN.Certificate.SharedKeys.v22416, maskMove41), (EN.Certificate.SharedKeys.v24331, maskMove66), (EN.Certificate.SharedKeys.v24379, maskMove42), (EN.Certificate.SharedKeys.v24553, maskMove86), (EN.Certificate.SharedKeys.v24582, maskMove51), (EN.Certificate.SharedKeys.v25170, maskMove71), (EN.Certificate.SharedKeys.v25216, maskMove52), (EN.Certificate.SharedKeys.v24902, maskMove82), (EN.Certificate.SharedKeys.v24957, maskMove53), (EN.Certificate.SharedKeys.v25379, maskMove72), (EN.Certificate.SharedKeys.v25415, maskMove54), (EN.Certificate.SharedKeys.v24902, maskMove87), (EN.Certificate.SharedKeys.v24957, maskMove55), (EN.Certificate.SharedKeys.v25379, maskMove73), (EN.Certificate.SharedKeys.v25415, maskMove56), (EN.Certificate.SharedKeys.v25442, maskMove83), (EN.Certificate.SharedKeys.v25471, maskMove57), (EN.Certificate.SharedKeys.v25515, maskMove74), (EN.Certificate.SharedKeys.v25573, maskMove58)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1217667) 33554432, #[(⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04771, maskMove26), (EN.Certificate.SharedKeys.v21753, maskMove88), (EN.Certificate.SharedKeys.v24133, maskMove43), (EN.Certificate.SharedKeys.v22081, maskMove67), (EN.Certificate.SharedKeys.v24177, maskMove44), (EN.Certificate.SharedKeys.v24494, maskMove80), (EN.Certificate.SharedKeys.v24529, maskMove45), (EN.Certificate.SharedKeys.v24763, maskMove68), (EN.Certificate.SharedKeys.v24818, maskMove46), (EN.Certificate.SharedKeys.v24494, maskMove89), (EN.Certificate.SharedKeys.v24529, maskMove47), (EN.Certificate.SharedKeys.v24763, maskMove69), (EN.Certificate.SharedKeys.v24818, maskMove48), (EN.Certificate.SharedKeys.v25060, maskMove81), (EN.Certificate.SharedKeys.v25099, maskMove49), (EN.Certificate.SharedKeys.v25316, maskMove70), (EN.Certificate.SharedKeys.v25345, maskMove50), (EN.Certificate.SharedKeys.v24553, maskMove86), (EN.Certificate.SharedKeys.v24582, maskMove51), (EN.Certificate.SharedKeys.v25170, maskMove71), (EN.Certificate.SharedKeys.v25216, maskMove52), (EN.Certificate.SharedKeys.v24902, maskMove82), (EN.Certificate.SharedKeys.v24957, maskMove53), (EN.Certificate.SharedKeys.v25379, maskMove72), (EN.Certificate.SharedKeys.v25415, maskMove54), (EN.Certificate.SharedKeys.v24902, maskMove87), (EN.Certificate.SharedKeys.v24957, maskMove55), (EN.Certificate.SharedKeys.v25379, maskMove73), (EN.Certificate.SharedKeys.v25415, maskMove56), (EN.Certificate.SharedKeys.v25442, maskMove83), (EN.Certificate.SharedKeys.v25471, maskMove57), (EN.Certificate.SharedKeys.v25515, maskMove74), (EN.Certificate.SharedKeys.v25573, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1390747) 33554432, #[(⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00443, maskMove90), (EN.Certificate.SharedKeys.v00982, maskMove91), (EN.Certificate.SharedKeys.v01652, maskMove92), (EN.Certificate.SharedKeys.v01652, maskMove93), (EN.Certificate.SharedKeys.v02384, maskMove94), (EN.Certificate.SharedKeys.v02491, maskMove95), (EN.Certificate.SharedKeys.v02996, maskMove96), (EN.Certificate.SharedKeys.v02996, maskMove97), (EN.Certificate.SharedKeys.v03504, maskMove98)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-114195) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00437, maskMove90), (EN.Certificate.SharedKeys.v01899, maskMove99), (EN.Certificate.SharedKeys.v02491, maskMove95), (EN.Certificate.SharedKeys.v02692, maskMove100), (EN.Certificate.SharedKeys.v02996, maskMove96), (EN.Certificate.SharedKeys.v02692, maskMove101), (EN.Certificate.SharedKeys.v02996, maskMove97), (EN.Certificate.SharedKeys.v03258, maskMove102), (EN.Certificate.SharedKeys.v03504, maskMove98)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (533707) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00439, maskMove103), (EN.Certificate.SharedKeys.v01229, maskMove104), (EN.Certificate.SharedKeys.v01652, maskMove92), (EN.Certificate.SharedKeys.v02177, maskMove105), (EN.Certificate.SharedKeys.v02384, maskMove94), (EN.Certificate.SharedKeys.v02692, maskMove100), (EN.Certificate.SharedKeys.v02996, maskMove96), (EN.Certificate.SharedKeys.v03258, maskMove102), (EN.Certificate.SharedKeys.v03504, maskMove98)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (533707) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1999563) 33554432, #[(⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01895, maskMove17), (EN.Certificate.SharedKeys.v04781, maskMove106), (EN.Certificate.SharedKeys.v06104, maskMove107), (EN.Certificate.SharedKeys.v07148, maskMove3), (EN.Certificate.SharedKeys.v08710, maskMove4), (EN.Certificate.SharedKeys.v07148, maskMove108), (EN.Certificate.SharedKeys.v08710, maskMove109), (EN.Certificate.SharedKeys.v11963, maskMove7), (EN.Certificate.SharedKeys.v12060, maskMove8), (EN.Certificate.SharedKeys.v07274, maskMove20), (EN.Certificate.SharedKeys.v12388, maskMove21), (EN.Certificate.SharedKeys.v09931, maskMove11), (EN.Certificate.SharedKeys.v12695, maskMove12), (EN.Certificate.SharedKeys.v09931, maskMove24), (EN.Certificate.SharedKeys.v12695, maskMove25), (EN.Certificate.SharedKeys.v13126, maskMove15), (EN.Certificate.SharedKeys.v13341, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-861651) 33554432, #[(⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01899, maskMove17), (EN.Certificate.SharedKeys.v04512, maskMove110), (EN.Certificate.SharedKeys.v06104, maskMove107), (EN.Certificate.SharedKeys.v06239, maskMove2), (EN.Certificate.SharedKeys.v08710, maskMove4), (EN.Certificate.SharedKeys.v06239, maskMove111), (EN.Certificate.SharedKeys.v08710, maskMove109), (EN.Certificate.SharedKeys.v09108, maskMove6), (EN.Certificate.SharedKeys.v12060, maskMove8), (EN.Certificate.SharedKeys.v12326, maskMove112), (EN.Certificate.SharedKeys.v12388, maskMove21), (EN.Certificate.SharedKeys.v12565, maskMove113), (EN.Certificate.SharedKeys.v12695, maskMove12), (EN.Certificate.SharedKeys.v12565, maskMove114), (EN.Certificate.SharedKeys.v12695, maskMove25), (EN.Certificate.SharedKeys.v12982, maskMove14), (EN.Certificate.SharedKeys.v13341, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-32447) 2097152, #[(⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01894, maskMove0), (EN.Certificate.SharedKeys.v05126, maskMove1), (EN.Certificate.SharedKeys.v06239, maskMove2), (EN.Certificate.SharedKeys.v07148, maskMove3), (EN.Certificate.SharedKeys.v08710, maskMove4), (EN.Certificate.SharedKeys.v08553, maskMove5), (EN.Certificate.SharedKeys.v09108, maskMove6), (EN.Certificate.SharedKeys.v11963, maskMove7), (EN.Certificate.SharedKeys.v12060, maskMove8), (EN.Certificate.SharedKeys.v09559, maskMove9), (EN.Certificate.SharedKeys.v12565, maskMove113), (EN.Certificate.SharedKeys.v09931, maskMove11), (EN.Certificate.SharedKeys.v12695, maskMove12), (EN.Certificate.SharedKeys.v12817, maskMove13), (EN.Certificate.SharedKeys.v12982, maskMove14), (EN.Certificate.SharedKeys.v13126, maskMove15), (EN.Certificate.SharedKeys.v13341, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-32447) 2097152, #[(⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04080
end
