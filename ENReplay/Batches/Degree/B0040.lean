module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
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
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2819417) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01408, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04115, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04359, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05629, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06753, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05643, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06759, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08437, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09297, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07239, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07774, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09973, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10613, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09980, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10620, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11064, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11466, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3368815) 33554432, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01407, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04243, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04359, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06311, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06753, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06325, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06759, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09141, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09297, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07587, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07774, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10332, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10613, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10339, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10620, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11241, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11466, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1652163) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01406, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05035, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05629, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06311, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06753, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07466, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08437, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09141, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09297, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09773, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09973, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10332, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10613, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10970, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11064, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11241, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11466, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1831017) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01405, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05061, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05643, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06325, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06759, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07466, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08437, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09141, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09297, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09780, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09980, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10339, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10620, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10970, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11064, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11241, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11466, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-18927909) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01404, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07030, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07239, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07587, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07774, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09773, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09973, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10332, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10613, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09780, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09980, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10339, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10620, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10970, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11064, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11241, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11466, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-559636232588699190337115915366005) 5111167220120220946834707324076032, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04115, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15998, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16072, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16367, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16631, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16632, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17713, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17885, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16819, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17177, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18326, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18768, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18327, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18769, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19245, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19783, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16828, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17188, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18331, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18774, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18332, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18775, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19249, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19788, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19919, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19970, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20262, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20532, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20263, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20533, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20687, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20754, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (747813260526801538596647141352301) 5111167220120220946834707324076032, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04114, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16040, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16072, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16565, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16631, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16567, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16632, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17860, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17885, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17115, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17177, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18719, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18768, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18720, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18769, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19741, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19783, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17126, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17188, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18725, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18774, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18726, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18775, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19746, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19788, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19944, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19970, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20484, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20532, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20485, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20533, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20717, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20754, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2411249445221223008383661875679755) 15333501660360662840504121972228096, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04113, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16273, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16367, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16565, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16631, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17713, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17860, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17885, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18285, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18326, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18719, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18768, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19211, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19245, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19741, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19783, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18290, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18331, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18725, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18774, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19215, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19249, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19746, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19788, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20223, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20262, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20484, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20532, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20668, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20687, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20717, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20754, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8083497) 67108864, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04112, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16275, EN.Certificate.DegreeTransfer.P005.m1747), (EN.Certificate.SharedKeys.v16369, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16567, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16632, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17713, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17860, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17885, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18286, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18327, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18720, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18769, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19211, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19245, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19741, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19783, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18291, EN.Certificate.DegreeTransfer.P005.m1768), (EN.Certificate.SharedKeys.v18332, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18726, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18775, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19215, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19249, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19746, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19788, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20224, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20263, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20485, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20533, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20668, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20687, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20717, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20754, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1162133) 67108864, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2874, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04111, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16776, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16819, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17115, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17177, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18285, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18326, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18719, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18768, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18286, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18327, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18720, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18769, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19211, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19245, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19741, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19783, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19898, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19919, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19944, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19970, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20223, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20262, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20484, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20532, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20224, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20263, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20485, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20533, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20668, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20687, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20717, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20754, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8506545) 67108864, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04110, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16785, EN.Certificate.DegreeTransfer.P005.m1763), (EN.Certificate.SharedKeys.v16828, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17126, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17188, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18290, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18331, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18725, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18774, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18291, EN.Certificate.DegreeTransfer.P005.m1768), (EN.Certificate.SharedKeys.v18332, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18726, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18775, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19215, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19249, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19746, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19788, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19898, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19919, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19944, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19970, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20223, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20262, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20484, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20532, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20224, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20263, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20485, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20533, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20668, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20687, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20717, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20754, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.DegreeTransfer.Extensions.x4_126_5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-94947) 4194304, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00473, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01429, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02634, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02783, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03223, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v01704, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03103, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03228, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03605, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3206549) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00476, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01286, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02557, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02629, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03091, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01704, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03103, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03228, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03605, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-91431) 16777216, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00485, EN.Certificate.DegreeTransfer.P002.m0762), (EN.Certificate.SharedKeys.v01277, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01696, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v02557, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03091, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02634, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03223, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v03103, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03605, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-602659) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00481, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01414, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01696, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v02629, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03091, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02783, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03223, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v03228, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03605, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1488149) 67108864, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01429, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04121, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04365, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05650, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06772, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06798, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08471, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09351, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07280, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07847, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10036, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10711, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10050, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10725, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11070, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11473, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2710775) 67108864, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01428, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04214, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04365, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06339, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06772, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06388, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06798, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09160, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09351, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07599, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07847, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10379, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10711, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10405, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10725, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11248, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11473, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-110165) 16777216, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01427, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05017, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05650, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06339, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06772, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07442, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08471, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09160, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09351, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09761, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10036, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10379, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10711, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10958, EN.Certificate.DegreeTransfer.P005.m1770), (EN.Certificate.SharedKeys.v11070, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11248, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11473, EN.Certificate.DegreeTransfer.P002.m0726)]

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-190359) 16777216, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01426, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05065, EN.Certificate.DegreeTransfer.P005.m1766), (EN.Certificate.SharedKeys.v05685, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06388, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06798, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07442, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08471, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09160, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09351, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09795, EN.Certificate.DegreeTransfer.P002.m0765), (EN.Certificate.SharedKeys.v10050, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10405, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10725, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10958, EN.Certificate.DegreeTransfer.P005.m1770), (EN.Certificate.SharedKeys.v11070, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11248, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11473, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2529709) 67108864, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01425, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07077, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07280, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07599, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07847, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09761, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10036, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10379, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10711, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09795, EN.Certificate.DegreeTransfer.P002.m0765), (EN.Certificate.SharedKeys.v10050, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10405, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10725, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10958, EN.Certificate.DegreeTransfer.P005.m1770), (EN.Certificate.SharedKeys.v11070, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11248, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11473, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3230851720862695222983033915491) 20282409603651670423947251286016, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04121, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15999, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16073, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16370, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16634, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16638, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17718, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17893, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16830, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18340, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18342, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16830, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18340, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18342, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19923, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20688, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-350227) 16777216, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04120, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16042, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16073, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16569, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16634, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16576, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16638, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17863, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17893, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17131, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18730, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18734, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17131, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18730, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18734, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19949, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20499, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20501, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-780985657446971615434631101795) 20282409603651670423947251286016, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04119, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16276, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16370, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16569, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16634, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17675, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17718, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17863, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17893, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18292, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18340, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18730, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19223, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18292, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18340, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18730, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19223, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20233, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20499, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20669, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20688, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4696177) 67108864, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04118, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16281, EN.Certificate.DegreeTransfer.P005.m1747), (EN.Certificate.SharedKeys.v16375, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16576, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16638, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17675, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17718, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17863, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17893, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18296, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18342, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18734, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19223, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18296, EN.Certificate.DegreeTransfer.P005.m1768), (EN.Certificate.SharedKeys.v18342, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18734, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19223, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20235, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20501, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20669, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20688, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4931579) 67108864, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04117, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16787, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16830, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17131, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18292, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18340, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18730, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18788, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18296, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18342, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18734, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18790, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19223, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19257, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19758, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19800, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19901, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19923, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19949, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20233, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20499, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20235, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20501, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20669, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20688, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (4931579) 67108864, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5218591) 67108864, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00501, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01445, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01720, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02710, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03140, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02710, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03140, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03239, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03622, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1760405) 33554432, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00508, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01303, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01720, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02574, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03140, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02574, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03140, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03149, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03622, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-498769) 67108864, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00500, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01335, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02574, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02710, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03140, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01728, EN.Certificate.DegreeTransfer.P002.m0767), (EN.Certificate.SharedKeys.v03149, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03239, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03622, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-498769) 67108864, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1721181) 33554432, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01445, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04126, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04371, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05664, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06785, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05664, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06785, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08477, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09357, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07285, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07853, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10043, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10043, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11075, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11479, EN.Certificate.DegreeTransfer.P002.m0726)]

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
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (697487) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01444, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04220, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04371, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06353, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06785, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06353, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06785, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09166, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09357, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07605, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07853, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10386, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10386, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11254, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11479, EN.Certificate.DegreeTransfer.P002.m0726)]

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

end EN.Certificate.ReplayDegreeRows.Rows02576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (809743) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01443, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05042, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05664, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06353, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06785, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07455, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08477, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09166, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09357, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09788, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10043, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10386, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10964, EN.Certificate.DegreeTransfer.P005.m1770), (EN.Certificate.SharedKeys.v11075, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11254, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11479, EN.Certificate.DegreeTransfer.P002.m0726)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (809743) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5430639) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01442, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07083, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07285, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07605, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07853, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09788, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10043, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10386, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09788, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v10043, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10386, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10718, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10964, EN.Certificate.DegreeTransfer.P005.m1770), (EN.Certificate.SharedKeys.v11075, EN.Certificate.DegreeTransfer.P005.m1769), (EN.Certificate.SharedKeys.v11254, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11479, EN.Certificate.DegreeTransfer.P002.m0726)]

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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1638693057539740945469371662585) 20282409603651670423947251286016, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04126, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16000, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16074, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16372, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16636, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16372, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16636, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17719, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17894, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16831, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19258, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16831, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19258, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19924, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19978, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20689, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-406642564437763137076691027210045599) 6928187166872959493434445777785061376, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04125, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16043, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16074, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16571, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16636, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16571, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16636, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17864, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17894, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17132, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19759, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17132, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19759, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19950, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19978, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20719, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-293757) 33554432, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04124, EN.Certificate.DegreeTransfer.P005.m1756), (EN.Certificate.SharedKeys.v16278, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16372, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16571, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16636, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17677, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17719, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17864, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17894, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18293, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19224, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19258, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19759, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18293, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19224, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19258, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19759, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20234, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20670, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20689, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20719, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-293757) 33554432, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4326903) 67108864, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04123, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16788, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16831, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17132, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18293, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18293, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18341, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18731, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18789, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19224, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19258, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19759, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19801, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19902, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19924, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19950, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19978, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20234, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20234, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20670, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20689, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20719, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4326903) 67108864, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-973801) 67108864, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00536, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01461, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01757, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03284, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03284, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03535, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03651, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-43473) 16777216, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00539, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01456, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01757, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02799, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03284, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02799, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03284, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03530, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03651, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1166481) 67108864, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00535, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02211, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02799, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03284, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03267, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03530, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03535, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03651, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1166481) 67108864, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-724581) 33554432, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01461, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04131, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04376, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06816, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06816, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08483, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09363, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07301, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10057, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10057, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11306, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11641, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-228119) 16777216, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01460, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04258, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04376, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06816, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06816, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09183, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09363, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07630, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10417, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10417, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11486, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11641, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-288709) 67108864, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01459, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05268, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06816, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08397, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08483, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09183, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09363, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09805, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10057, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10417, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11081, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11306, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11486, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11641, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-288709) 67108864, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01459, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05268, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06816, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08397, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08483, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09183, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09363, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09805, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10057, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10417, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11081, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11306, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11486, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11641, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-107599) 33554432, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01458, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07102, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07301, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07630, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09805, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10057, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10417, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09805, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10057, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10417, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10732, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11081, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11306, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11486, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11641, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-269221) 16777216, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04131, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16001, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16075, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16641, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16641, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17720, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17895, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16834, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19301, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16834, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19301, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19925, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19979, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20323, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20323, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20727, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20784, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8825) 16777216, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04130, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16046, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16075, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16579, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16641, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16579, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16641, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17867, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17895, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19802, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19802, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19952, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19979, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20550, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20550, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20757, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20784, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-130717) 67108864, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04129, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16311, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16579, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16641, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17706, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17720, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17867, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17895, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18298, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19259, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19301, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19802, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18298, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19259, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19301, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19802, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20275, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20323, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20550, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20690, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20727, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20757, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20784, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-130717) 67108864, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-19003) 2097152, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04128, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16791, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16834, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17135, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18298, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18298, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18343, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18736, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18791, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19259, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19301, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19802, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19853, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19904, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19925, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19952, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19979, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20275, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20323, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20550, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20275, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20323, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20550, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20608, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20690, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20727, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20757, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20784, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-19003) 2097152, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1726771) 16777216, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00574, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01482, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01774, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02818, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03306, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03322, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03560, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03685, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-942625) 16777216, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00573, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01513, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01774, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02875, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03306, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02896, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03322, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03575, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03685, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2618799) 33554432, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00572, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02100, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02818, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02875, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03306, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03206, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03560, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03575, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03685, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7923517) 67108864, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00571, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02232, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02896, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03322, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03206, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03560, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03575, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03685, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-377677) 33554432, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01482, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04137, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04382, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05697, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06823, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06829, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08493, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09375, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07313, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10744, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10083, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11648, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1453005) 67108864, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01481, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04265, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04382, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06416, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06823, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06423, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06829, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09190, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09375, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07643, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10424, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10744, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10438, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11493, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11648, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1325755) 67108864, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01480, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05226, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05697, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06416, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06823, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08356, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08493, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09190, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09375, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09812, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10424, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10744, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11088, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11493, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11648, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-236409) 8388608, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01479, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05275, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06423, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06829, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08356, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08493, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09190, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09375, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09826, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10083, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10438, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11088, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11493, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11648, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02608
end
