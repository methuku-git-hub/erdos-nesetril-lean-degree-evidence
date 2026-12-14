module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2915421) 67108864, #[(⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01303, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04220, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04328, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06219, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06673, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06219, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06673, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09097, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09227, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07605, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07792, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10285, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10285, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11206, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11431, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (70899) 2097152, #[(⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01302, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v04998, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05501, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06219, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06673, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07421, EN.Certificate.DegreeTransfer.P005.m1854), (EN.Certificate.SharedKeys.v08346, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09097, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09227, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09751, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09866, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10285, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10936, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11005, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11206, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11431, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (70899) 2097152, #[(⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2632903) 67108864, #[(⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01301, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07048, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07255, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07605, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07792, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09751, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09866, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10285, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09751, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09866, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10285, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10936, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11005, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11206, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11431, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4530979) 67108864, #[(⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04221, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16033, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16090, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16935, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17238, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16935, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17238, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18866, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19343, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20831, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17293, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17349, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19537, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19537, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20946, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20992, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20149, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21217, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21251, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5639587) 67108864, #[(⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04220, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16043, EN.Certificate.DegreeTransfer.P005.m1888), (EN.Certificate.SharedKeys.v16090, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16960, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17238, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16960, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17238, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18878, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19343, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17278, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20932, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17132, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17349, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19130, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19130, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20854, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20992, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20160, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1919), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21251, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4293097) 67108864, #[(⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04219, EN.Certificate.DegreeTransfer.P006.m1920), (EN.Certificate.SharedKeys.v16860, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16935, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16960, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17238, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18830, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18866, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18878, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19343, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19018, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20807, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20831, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20932, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19040, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19537, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19130, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20816, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20946, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20854, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20992, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P006.m1921), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1919), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21180, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21217, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21251, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4293097) 67108864, #[(⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (580587) 16777216, #[(⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04218, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17015, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17278, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19018, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19018, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20807, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20831, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20932, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20110, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20149, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20160, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P006.m1921), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1919), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21180, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21217, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21251, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (933591) 16777216, #[(⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04217, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17029, EN.Certificate.DegreeTransfer.P005.m1918), (EN.Certificate.SharedKeys.v17293, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17132, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17349, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19040, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19537, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19130, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19040, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19537, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19130, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19647, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20816, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20946, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20854, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20992, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20110, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20149, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20160, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P006.m1921), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1919), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21180, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21217, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21251, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (6386729) 67108864, #[(⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01328, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04084, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04334, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05515, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06680, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05557, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06720, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08359, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09234, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07231, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07760, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09873, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10492, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09915, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10541, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11012, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11438, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7869287) 67108864, #[(⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01323, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04227, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04334, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06226, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06680, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06268, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06720, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09103, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09234, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07575, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07760, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10286, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10492, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10317, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10541, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11213, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11438, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (989235) 67108864, #[(⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01322, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05005, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05515, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06226, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06680, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07433, EN.Certificate.DegreeTransfer.P005.m1854), (EN.Certificate.SharedKeys.v08359, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09103, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09234, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09752, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09873, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10286, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10492, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10943, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11012, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11213, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11438, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (827227) 33554432, #[(⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01321, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05023, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05557, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06268, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06720, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07433, EN.Certificate.DegreeTransfer.P005.m1854), (EN.Certificate.SharedKeys.v08359, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09103, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09234, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09768, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09915, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10317, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10541, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10943, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11012, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11213, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11438, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1653223) 16777216, #[(⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01320, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07022, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07231, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07575, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07760, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09752, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09873, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10286, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10492, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09768, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09915, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10317, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10541, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10943, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11012, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11213, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11438, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5688775) 33554432, #[(⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04228, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16034, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16091, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16936, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17239, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16949, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17246, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18867, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19344, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19109, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17290, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17346, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19536, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19646, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19541, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19651, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20947, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20993, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20143, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21218, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21252, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (612245) 67108864, #[(⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04227, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16044, EN.Certificate.DegreeTransfer.P005.m1888), (EN.Certificate.SharedKeys.v16091, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16961, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17239, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17246, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18879, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19344, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17279, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20933, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17129, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17346, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19129, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19646, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19134, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19651, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20855, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20993, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21130, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21252, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-10182751) 67108864, #[(⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04226, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16861, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16936, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16961, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17239, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18831, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18867, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18879, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19344, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19019, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19109, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20808, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20933, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19039, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19536, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19129, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19646, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20817, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20947, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20855, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20993, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21218, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21252, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1339727) 8388608, #[(⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04225, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16867, EN.Certificate.DegreeTransfer.P005.m1912), (EN.Certificate.SharedKeys.v16949, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17246, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18831, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18867, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18879, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19344, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20808, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20933, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19044, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19541, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19134, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19651, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20817, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20947, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20855, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20993, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21096, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21130, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21218, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21252, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6749623) 33554432, #[(⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04224, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17016, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17279, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19019, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19109, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20808, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20933, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20104, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20143, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21096, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21130, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21218, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21252, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1603425) 33554432, #[(⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04223, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17026, EN.Certificate.DegreeTransfer.P005.m1918), (EN.Certificate.SharedKeys.v17290, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17129, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17346, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19039, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19536, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19129, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19646, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19044, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19541, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19134, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19651, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20817, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20947, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20855, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20993, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20104, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20143, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21091, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21128, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21096, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21130, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21218, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21252, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1856877) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00494, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01349, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02577, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02714, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03133, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01737, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03162, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03245, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03619, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (1856877) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-9227283) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00505, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01299, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01716, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02577, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03133, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02577, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03133, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03162, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03619, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-898747) 16777216, #[(⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00498, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01436, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01716, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02714, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03133, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02714, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03133, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03245, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03619, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8873721) 67108864, #[(⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01344, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04233, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04340, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06233, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06687, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06289, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06733, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09116, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09262, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07611, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07806, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10298, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10520, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10351, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10576, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11220, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11445, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1456851) 67108864, #[(⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01349, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04090, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04340, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05522, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06687, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06733, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08373, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09262, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07261, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07806, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09894, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10520, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09943, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10576, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11037, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11445, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1814339) 33554432, #[(⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01343, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04997, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05522, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06233, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06687, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07415, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08373, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09116, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09262, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09749, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09894, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10298, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10520, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10940, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11037, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11220, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11445, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3100527) 33554432, #[(⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01342, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05041, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06289, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06733, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07415, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08373, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09116, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09262, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09789, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09943, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10351, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10576, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10940, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11037, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11220, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11445, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-838851) 67108864, #[(⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01341, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07055, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07261, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07611, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07806, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09749, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09894, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10298, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10520, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09789, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09943, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10351, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10576, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10940, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11037, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11220, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11445, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-962085) 33554432, #[(⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04233, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v16035, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16092, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16937, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17240, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17247, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18868, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19345, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19110, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19119, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17281, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19509, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19519, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20151, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20430, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21158, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21163, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21253, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-962085) 33554432, #[(⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04233, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v16035, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16092, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16937, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17240, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17247, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18868, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19345, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19110, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19119, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17281, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19509, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19519, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20151, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20430, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21158, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21163, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21253, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5011495) 33554432, #[(⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04232, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v16862, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16937, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16937, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17240, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18832, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18868, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18868, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19345, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19020, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19110, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19509, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20809, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19020, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19509, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19110, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20809, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21092, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21158, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21182, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21253, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2435217) 33554432, #[(⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04231, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v16868, EN.Certificate.DegreeTransfer.P005.m1912), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17247, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18832, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18868, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18868, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19345, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19029, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19119, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19519, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20809, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19029, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19519, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19119, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20809, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21099, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21163, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21182, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21253, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (3031985) 67108864, #[(⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04230, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v17018, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17281, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19020, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19110, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19509, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19029, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19119, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19519, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20809, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20111, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20151, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20151, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20430, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21092, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21158, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21099, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21163, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21182, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21253, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3031985) 67108864, #[(⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04230, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v17018, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17281, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19020, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19110, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19509, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19619, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19029, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19119, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19519, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19629, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20809, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20836, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20935, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20968, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20111, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20151, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20151, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20430, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21092, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21112, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21158, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21099, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21121, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21163, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21182, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21219, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21253, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-111717) 16777216, #[(⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00518, EN.Certificate.DegreeTransfer.P002.m0757), (EN.Certificate.SharedKeys.v01370, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02616, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02671, EN.Certificate.DegreeTransfer.P002.m0755), (EN.Certificate.SharedKeys.v03183, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01750, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03195, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03195, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03635, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-111717) 16777216, #[(⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00518, EN.Certificate.DegreeTransfer.P002.m0757), (EN.Certificate.SharedKeys.v01370, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02616, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02671, EN.Certificate.DegreeTransfer.P002.m0755), (EN.Certificate.SharedKeys.v03183, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01750, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03195, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03195, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03635, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1837137) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00522, EN.Certificate.DegreeTransfer.P002.m0757), (EN.Certificate.SharedKeys.v01359, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01744, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02616, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03183, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02671, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03183, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v03195, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03635, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1837137) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00522, EN.Certificate.DegreeTransfer.P002.m0757), (EN.Certificate.SharedKeys.v01359, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01744, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02616, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03183, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02671, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03183, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v03195, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03635, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6088333) 33554432, #[(⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01365, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04237, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04347, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06247, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06701, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06275, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06727, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09123, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09269, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07615, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07813, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10305, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10527, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10344, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10569, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11227, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11452, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-54685) 33554432, #[(⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01370, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04096, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04347, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05536, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06701, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05564, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06727, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08387, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09269, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07267, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07813, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09901, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10527, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09936, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10569, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11044, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11452, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8206465) 67108864, #[(⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01363, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05028, EN.Certificate.DegreeTransfer.P005.m1766), (EN.Certificate.SharedKeys.v05564, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06275, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06727, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07427, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08387, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09123, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09269, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09783, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v09936, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10344, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10569, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10950, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11044, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11227, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11452, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3208925) 33554432, #[(⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01364, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05010, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05536, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06247, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06701, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07427, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08387, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09123, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09269, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09755, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09901, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10305, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10527, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10950, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11044, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11227, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11452, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1956841) 67108864, #[(⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01362, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07062, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07267, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07615, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07813, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09755, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09901, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10305, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10527, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09783, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v09936, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10344, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10569, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10950, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11044, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11227, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11452, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4819499) 67108864, #[(⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3064, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04237, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v16036, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16093, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16938, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17242, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16950, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17242, EN.Certificate.DegreeTransfer.P006.m1926), (EN.Certificate.SharedKeys.v18869, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19346, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19112, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19117, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17282, EN.Certificate.DegreeTransfer.P006.m1927), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P006.m1928), (EN.Certificate.SharedKeys.v19517, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19511, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P006.m1929), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P006.m1930), (EN.Certificate.SharedKeys.v20152, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20431, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P006.m1931), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21254, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4819499) 67108864, #[(⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04237, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v16036, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16093, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16938, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17242, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16950, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17242, EN.Certificate.DegreeTransfer.P006.m1926), (EN.Certificate.SharedKeys.v18869, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19346, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19112, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19117, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17282, EN.Certificate.DegreeTransfer.P006.m1927), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P006.m1928), (EN.Certificate.SharedKeys.v19517, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19511, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P006.m1929), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P006.m1930), (EN.Certificate.SharedKeys.v20152, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20431, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P006.m1931), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21254, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1829395) 33554432, #[(⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04236, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v16863, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16938, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16950, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17242, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18833, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18869, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18869, EN.Certificate.DegreeTransfer.P006.m1932), (EN.Certificate.SharedKeys.v19346, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19022, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19112, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19511, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20810, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19027, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19517, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19117, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20810, EN.Certificate.DegreeTransfer.P006.m1933), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P006.m1929), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P006.m1934), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P006.m1930), (EN.Certificate.SharedKeys.v21094, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21183, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P006.m1935), (EN.Certificate.SharedKeys.v21254, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1829395) 33554432, #[(⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04236, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v16863, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16938, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16950, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17242, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18833, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18869, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18869, EN.Certificate.DegreeTransfer.P006.m1932), (EN.Certificate.SharedKeys.v19346, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19022, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19112, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19511, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20810, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19027, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19517, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19117, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20810, EN.Certificate.DegreeTransfer.P006.m1933), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P006.m1929), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P006.m1934), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P006.m1930), (EN.Certificate.SharedKeys.v21094, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21183, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P006.m1935), (EN.Certificate.SharedKeys.v21254, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5565935) 67108864, #[(⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04235, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v17019, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17282, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19022, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19112, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19511, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19027, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19117, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19517, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20810, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20112, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20152, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20152, EN.Certificate.DegreeTransfer.P006.m1936), (EN.Certificate.SharedKeys.v20431, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21094, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21094, EN.Certificate.DegreeTransfer.P006.m1937), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P006.m1931), (EN.Certificate.SharedKeys.v21183, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P006.m1935), (EN.Certificate.SharedKeys.v21254, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (5565935) 67108864, #[(⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04235, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v17019, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17282, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19022, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19112, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19511, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19621, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19027, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19117, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19517, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19627, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20810, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20837, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20936, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20969, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20112, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20152, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20152, EN.Certificate.DegreeTransfer.P006.m1936), (EN.Certificate.SharedKeys.v20431, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21094, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21094, EN.Certificate.DegreeTransfer.P006.m1937), (EN.Certificate.SharedKeys.v21119, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21114, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21159, EN.Certificate.DegreeTransfer.P006.m1931), (EN.Certificate.SharedKeys.v21183, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21220, EN.Certificate.DegreeTransfer.P006.m1935), (EN.Certificate.SharedKeys.v21254, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4402067) 33554432, #[(⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01402, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04244, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04358, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06310, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06752, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06324, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06758, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09140, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09295, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07586, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07773, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10331, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10611, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10338, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10618, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11240, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11465, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (10154079) 67108864, #[(⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01407, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04114, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04358, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05627, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06752, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05641, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06758, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08433, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09295, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07238, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07773, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09971, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10611, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09978, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10618, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11062, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11465, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2784325) 67108864, #[(⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01401, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05033, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05627, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06310, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06752, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07464, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08433, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09140, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09295, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09772, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09971, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10331, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10611, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10968, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11062, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11240, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11465, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2314763) 33554432, #[(⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01400, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05059, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05641, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06324, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06758, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07464, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08433, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09140, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09295, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09779, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09978, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10338, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10618, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10968, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11062, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11240, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11465, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6635875) 67108864, #[(⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01399, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07029, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07238, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07586, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07773, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09772, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09971, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10331, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10611, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09779, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09978, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10338, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10618, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10968, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11062, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11240, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11465, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (6361153) 67108864, #[(⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04244, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16037, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16094, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16939, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17243, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17248, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18870, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19347, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17120, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17332, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19111, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19620, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19118, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19628, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20838, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20970, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17286, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17339, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19524, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19634, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19526, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19636, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20940, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20975, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20150, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20425, EN.Certificate.DegreeTransfer.P006.m1938), (EN.Certificate.SharedKeys.v21113, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21160, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21120, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21164, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21221, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21255, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5397679) 16777216, #[(⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04243, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16040, EN.Certificate.DegreeTransfer.P005.m1888), (EN.Certificate.SharedKeys.v16094, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16955, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17243, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16956, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17248, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18874, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19347, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17280, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17332, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19510, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19620, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19518, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19628, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20937, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20970, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17126, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17339, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19123, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19634, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19125, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19636, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20842, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20975, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20145, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20425, EN.Certificate.DegreeTransfer.P006.m1938), (EN.Certificate.SharedKeys.v21124, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21160, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21126, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21164, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21223, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21255, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-20742565) 67108864, #[(⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04242, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16864, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16939, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16955, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17243, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18834, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18870, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18874, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19347, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19021, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19111, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19510, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19620, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20811, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20838, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20937, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20970, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19033, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19524, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19123, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19634, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20813, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20940, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20842, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20975, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21093, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21113, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21124, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21160, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21184, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21221, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21223, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21255, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6441979) 33554432, #[(⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04241, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16869, EN.Certificate.DegreeTransfer.P005.m1912), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v16956, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17248, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18834, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18870, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18874, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19347, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19028, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19118, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19518, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19628, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20811, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20838, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20937, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20970, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19035, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19526, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19125, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19636, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20813, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20940, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20842, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20975, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21098, EN.Certificate.DegreeTransfer.P006.m1937), (EN.Certificate.SharedKeys.v21120, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21126, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21164, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21184, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21221, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21223, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21255, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1297563) 16777216, #[(⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04240, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17017, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17120, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17280, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17332, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19021, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19111, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19510, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19620, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19028, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19118, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19518, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19628, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20811, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20838, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20937, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20970, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20106, EN.Certificate.DegreeTransfer.P006.m1939), (EN.Certificate.SharedKeys.v20150, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20145, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20425, EN.Certificate.DegreeTransfer.P006.m1938), (EN.Certificate.SharedKeys.v21093, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21113, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21124, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21160, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21098, EN.Certificate.DegreeTransfer.P006.m1937), (EN.Certificate.SharedKeys.v21120, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21126, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21164, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21184, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21221, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21223, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21255, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (4740397) 33554432, #[(⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04239, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17023, EN.Certificate.DegreeTransfer.P005.m1918), (EN.Certificate.SharedKeys.v17286, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17126, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17339, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19033, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19524, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19123, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19634, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19035, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19526, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19125, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19636, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20813, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20940, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20842, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20975, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20106, EN.Certificate.DegreeTransfer.P006.m1939), (EN.Certificate.SharedKeys.v20150, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20145, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20425, EN.Certificate.DegreeTransfer.P006.m1938), (EN.Certificate.SharedKeys.v21093, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21113, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21124, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21160, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21098, EN.Certificate.DegreeTransfer.P006.m1937), (EN.Certificate.SharedKeys.v21120, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21126, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21164, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21184, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21221, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21223, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21255, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1659999) 33554432, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01386, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04102, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04352, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05620, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06745, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05620, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06745, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08420, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09275, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07219, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07753, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09950, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09950, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11050, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11458, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1181989) 33554432, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01382, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04249, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04352, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06303, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06745, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06303, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06745, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09128, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09275, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07568, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07753, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10312, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10312, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11233, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11458, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows02864
end
