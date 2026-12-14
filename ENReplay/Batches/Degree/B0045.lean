module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (665461) 16777216, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01381, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05048, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05620, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06303, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06745, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07470, EN.Certificate.DegreeTransfer.P005.m1854), (EN.Certificate.SharedKeys.v08420, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09128, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09275, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09763, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09950, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10312, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10959, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11050, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11233, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11458, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (665461) 16777216, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2234535) 33554432, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01380, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07015, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07219, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07568, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07753, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09763, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09950, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10312, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09763, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09950, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10312, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10583, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10959, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11050, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11233, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11458, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-11881155) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04250, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16038, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16095, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16954, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17250, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16954, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17250, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18873, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19350, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20839, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17288, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17345, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19540, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19540, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20951, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20994, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20142, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21222, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21256, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5837395) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04249, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16045, EN.Certificate.DegreeTransfer.P005.m1888), (EN.Certificate.SharedKeys.v16095, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17250, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17250, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18882, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19350, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17284, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20938, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17128, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17345, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19133, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19133, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20856, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20994, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20155, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21256, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5201673) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04248, EN.Certificate.DegreeTransfer.P006.m1920), (EN.Certificate.SharedKeys.v16871, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16954, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17250, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18837, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18873, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18882, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19350, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19032, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20812, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20839, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20938, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19043, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19540, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19133, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20821, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20951, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20856, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20994, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21185, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21222, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21256, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5201673) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2584109) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04247, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17021, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17284, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19032, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19032, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20812, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20839, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20938, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20103, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20142, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20155, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21185, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21222, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21256, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3183877) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04246, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17025, EN.Certificate.DegreeTransfer.P005.m1918), (EN.Certificate.SharedKeys.v17288, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17128, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17345, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19043, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19540, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19133, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19043, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19540, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19133, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19650, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20821, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20951, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20856, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20994, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20103, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20142, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20155, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21185, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21222, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21256, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (977279) 33554432, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04254, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v16041, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16096, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17251, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17251, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18875, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19351, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17125, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17338, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20843, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17285, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17338, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20941, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20144, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20424, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21257, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (977279) 33554432, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04254, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v16041, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16096, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17251, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17251, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18875, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19351, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17125, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17338, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20843, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17285, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17338, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20941, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20144, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20424, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21257, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-16426957) 67108864, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04253, EN.Certificate.DegreeTransfer.P006.m1925), (EN.Certificate.SharedKeys.v16872, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17251, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18838, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18875, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18875, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19351, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19034, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20814, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20843, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20941, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19034, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20814, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20941, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20843, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21097, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21186, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21257, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-16426957) 67108864, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (840855) 8388608, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04252, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v17022, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17125, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17285, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17338, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19034, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19034, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20814, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20843, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20941, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20105, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20144, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20144, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20424, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21097, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21097, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21186, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21257, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (840855) 8388608, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04252, EN.Certificate.DegreeTransfer.P006.m1924), (EN.Certificate.SharedKeys.v17022, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17125, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17285, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17338, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19034, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19034, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19124, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19525, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19635, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20814, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20843, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20941, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20976, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20105, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20144, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20144, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20424, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21097, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21097, EN.Certificate.DegreeTransfer.P006.m1923), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21125, EN.Certificate.DegreeTransfer.P006.m1922), (EN.Certificate.SharedKeys.v21166, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21186, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21224, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21257, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-864435) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00539, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01460, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01758, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03285, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03285, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03534, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03652, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-864435) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00539, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01460, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01758, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03285, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03285, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03534, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03652, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-437173) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00538, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02212, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03285, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03268, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03534, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03534, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03652, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-437173) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-808011) 67108864, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01456, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04258, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04375, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06408, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06815, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06408, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06815, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09182, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09362, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07630, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10416, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10416, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11484, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11639, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-338503) 16777216, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01460, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04130, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04375, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06815, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06815, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08482, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09362, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07300, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10056, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10056, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11304, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11639, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-234541) 33554432, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01455, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05266, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06408, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06815, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08395, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08482, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09182, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09362, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09804, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10056, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10416, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11079, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11304, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11484, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11639, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-234541) 33554432, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-545349) 67108864, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01454, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07101, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07300, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07630, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09804, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10056, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10416, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09804, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10056, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10416, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10731, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11079, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11304, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11484, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11639, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-289759) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04258, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16046, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16097, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17254, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17254, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18886, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19355, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20857, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17296, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20953, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20166, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20436, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21375, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-289759) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04258, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16046, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16097, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17254, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17254, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18886, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19355, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20857, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17296, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20953, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20166, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20436, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21375, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-331577) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04257, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v16875, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17254, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18842, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18886, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18886, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19355, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19053, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20823, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20857, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20953, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19053, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20823, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20953, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20857, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21100, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21289, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21375, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-331577) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-182637) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04256, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v17032, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17296, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19053, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19053, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20823, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20857, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20953, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20117, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20166, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20166, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20436, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21100, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21100, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21289, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21375, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-182637) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04256, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v17032, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17296, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19053, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19053, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19143, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19550, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19660, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20823, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20857, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20953, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20995, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20117, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20166, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20166, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20436, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21100, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21100, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21131, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21258, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21289, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21333, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21375, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (262769) 67108864, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00573, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01481, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01773, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02817, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03305, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02859, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03321, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03559, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03684, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (298393) 67108864, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00569, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01518, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01773, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02880, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03305, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02901, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03321, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03580, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03684, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (105489) 33554432, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00568, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02099, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02817, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02880, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03305, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03205, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03559, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03580, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03684, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-230865) 8388608, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00567, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02231, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02859, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02901, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03321, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03205, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03559, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03580, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03684, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-371237) 67108864, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01513, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04265, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04392, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06436, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06841, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06450, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06847, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09208, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09393, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07643, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07903, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10451, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10771, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10458, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10778, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11522, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11677, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-358491) 67108864, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01518, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04148, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04392, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05724, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06841, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06847, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08505, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09393, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07318, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07903, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10089, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10771, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10096, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10778, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11337, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11677, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-766969) 33554432, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01512, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05287, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05724, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06436, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06841, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08407, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08505, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09208, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09393, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09832, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10089, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10451, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10771, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11112, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11337, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11522, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11677, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-809241) 67108864, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01511, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05301, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06450, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06847, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08407, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08505, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09208, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09393, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09839, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10096, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10458, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10778, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11112, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11337, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11522, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11677, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-272295) 33554432, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01510, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07121, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07318, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07643, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07903, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09832, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10089, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10451, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10771, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09839, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10096, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10458, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10778, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11112, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11337, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11522, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11677, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-992441) 67108864, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01481, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04136, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04381, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05696, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06822, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06828, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08492, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09374, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07312, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07890, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10068, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10743, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10082, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10757, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11311, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11646, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-230003) 33554432, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01476, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04264, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04381, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06415, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06822, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06422, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06828, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09189, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09374, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07642, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07890, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10423, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10743, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10437, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10757, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11491, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11646, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-146807) 8388608, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01475, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05224, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05696, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06415, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06822, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08353, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08492, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09189, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09374, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09811, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10068, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10423, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10743, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11086, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11311, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11491, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11646, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-386965) 67108864, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01474, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05273, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06422, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06828, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08353, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08492, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09189, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09374, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09825, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10082, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10437, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10757, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11086, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11311, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11491, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11646, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2651991) 67108864, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01473, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07114, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07312, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07642, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07890, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09811, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10068, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10423, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10743, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09825, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10082, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10437, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10757, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11086, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11311, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11491, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11646, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-60739) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04265, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16047, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16098, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16970, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17255, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17256, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18888, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19357, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17137, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17354, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19662, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19146, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19663, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20859, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20997, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17300, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17358, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19555, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19666, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19557, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19668, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20957, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21000, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20169, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20439, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21133, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21260, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21135, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21262, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21334, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21376, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (692931) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04264, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16049, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16098, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16974, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17255, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17256, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18890, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19357, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17297, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17354, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19551, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19662, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19552, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19663, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20954, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20997, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17140, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17358, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19148, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19666, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19150, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19668, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20861, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21000, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20171, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20439, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21136, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21260, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21138, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21262, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21336, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21376, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-568045) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04263, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16876, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16970, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v16974, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17255, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18843, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18888, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18890, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19357, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19054, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19551, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19662, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20824, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20859, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20954, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20997, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19057, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19555, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19148, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19666, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20826, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20957, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20861, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21000, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21101, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21133, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21136, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21260, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21290, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21334, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21336, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21376, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-65805) 16777216, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04262, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16877, EN.Certificate.DegreeTransfer.P006.m2003), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17256, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18843, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18888, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18890, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19357, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19055, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19146, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19552, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19663, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20824, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20859, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20954, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20997, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19059, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19557, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19150, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19668, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20826, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20957, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20861, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21000, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21103, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21135, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21138, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21262, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21290, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21334, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21336, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21376, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (879679) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04261, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17033, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17137, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17297, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17354, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19054, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19551, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19662, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19055, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19146, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19552, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19663, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20824, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20859, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20954, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20997, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20119, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20169, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20171, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20439, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21101, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21133, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21136, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21260, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21103, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21135, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21138, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21262, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21290, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21334, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21336, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21376, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (45543) 16777216, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04260, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17036, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17300, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17140, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17358, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19057, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19555, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19148, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19666, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19059, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19557, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19150, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19668, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20826, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20957, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20861, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21000, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20119, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20169, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20171, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20439, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21101, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21133, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21136, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21260, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21103, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21135, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21138, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21262, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21290, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21334, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21336, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21376, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-28625) 8388608, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01497, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04142, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04386, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06834, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06834, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08498, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09380, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07306, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07883, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10075, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10075, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11317, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11652, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-222537) 67108864, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01493, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04270, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04386, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06429, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06834, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06429, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06834, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09195, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09380, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07635, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07883, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10430, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10430, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11497, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11652, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-92337) 16777216, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01492, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05280, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06429, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06834, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08401, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08498, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09195, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09380, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09818, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10075, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10430, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11092, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11317, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11497, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11652, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-92337) 16777216, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-370559) 67108864, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01491, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07107, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07306, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07635, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07883, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09818, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10075, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10430, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09818, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10075, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10430, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10750, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11092, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11317, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11497, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11652, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-47129) 33554432, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04271, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16048, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16099, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17257, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17257, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18889, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19358, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17138, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20860, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20998, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17299, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17357, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19556, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19556, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20958, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21001, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20168, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20438, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21335, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21377, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-143063) 33554432, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04270, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16050, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16099, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17257, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17257, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18891, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19358, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17298, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19553, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19553, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20955, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20998, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17139, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17357, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19149, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19149, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20862, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21001, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20170, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20438, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21337, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21377, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (109073) 67108864, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04269, EN.Certificate.DegreeTransfer.P006.m2006), (EN.Certificate.SharedKeys.v16878, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17257, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18844, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18889, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18891, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19358, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19056, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19553, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20825, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20860, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20955, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20998, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19058, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19556, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19149, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20827, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20958, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20862, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21001, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21102, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21291, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21335, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21337, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21377, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (109073) 67108864, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-264495) 67108864, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04268, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17034, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17138, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17298, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19056, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19553, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19056, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19553, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19664, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20825, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20860, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20955, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v20998, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20118, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20168, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20170, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20438, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21102, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21102, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21291, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21335, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21337, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21377, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (287165) 33554432, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04267, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17035, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17299, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17139, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17357, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19058, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19556, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19149, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19058, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19556, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19149, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19667, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20827, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20958, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20862, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21001, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20118, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20168, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20170, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20438, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21102, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21102, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21134, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21137, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21261, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21291, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21335, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21337, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21377, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-131913) 8388608, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00608, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01539, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01789, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02803, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03354, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02942, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03478, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03532, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03716, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-164815) 16777216, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00604, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01676, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01789, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03032, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03354, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03074, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03478, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03614, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03716, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-15843) 1048576, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00603, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02041, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02803, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03032, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03354, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03097, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03532, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03614, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03716, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02928
end
