module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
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
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-521261) 67108864, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00676, EN.Certificate.DegreeTransfer.P003.m1004), (EN.Certificate.SharedKeys.v01618, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01831, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02921, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03441, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02976, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03441, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03599, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03758, EN.Certificate.DegreeTransfer.P002.m0775)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1092343) 33554432, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00675, EN.Certificate.DegreeTransfer.P003.m1004), (EN.Certificate.SharedKeys.v02141, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02921, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02976, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03441, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03169, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03599, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03599, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03758, EN.Certificate.DegreeTransfer.P002.m0775)]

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1092343) 33554432, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00675, EN.Certificate.DegreeTransfer.P003.m1004), (EN.Certificate.SharedKeys.v02141, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02921, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02976, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03441, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03169, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03599, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03599, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03758, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1226485) 67108864, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01613, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04300, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04423, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06499, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06901, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06527, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06927, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09256, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09437, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07699, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08013, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10514, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10823, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10598, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10862, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11574, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11729, EN.Certificate.DegreeTransfer.P002.m0797)]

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-466579) 33554432, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01618, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04178, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04423, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05737, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06901, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05763, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06927, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08510, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09437, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07377, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08013, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10136, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10823, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10168, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10862, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11392, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11729, EN.Certificate.DegreeTransfer.P002.m0797)]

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1149557) 33554432, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01611, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05322, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05763, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06527, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06927, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08381, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08510, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09256, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09437, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09958, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10168, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10598, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10862, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11167, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11392, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11574, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11729, EN.Certificate.DegreeTransfer.P002.m0797)]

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-204643) 16777216, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01612, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05259, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05737, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06499, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06901, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08381, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08510, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09256, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09437, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09888, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10136, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10514, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10823, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11167, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11392, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11574, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11729, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-832177) 33554432, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01610, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07180, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07377, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07699, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08013, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09888, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10136, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10514, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10823, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09958, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10168, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10598, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10862, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11167, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11392, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11574, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11729, EN.Certificate.DegreeTransfer.P002.m0797)]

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
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (328937) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04300, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v16055, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16104, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16983, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17265, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16995, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17265, EN.Certificate.DegreeTransfer.P006.m2014), (EN.Certificate.SharedKeys.v18903, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19371, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17373, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19167, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19172, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17307, EN.Certificate.DegreeTransfer.P006.m2015), (EN.Certificate.SharedKeys.v17373, EN.Certificate.DegreeTransfer.P006.m2016), (EN.Certificate.SharedKeys.v19572, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19566, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m2017), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m2018), (EN.Certificate.SharedKeys.v20191, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20458, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21382, EN.Certificate.DegreeTransfer.P006.m1972)]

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
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (328937) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04300, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v16055, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16104, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16983, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17265, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16995, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17265, EN.Certificate.DegreeTransfer.P006.m2014), (EN.Certificate.SharedKeys.v18903, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19371, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17373, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19167, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19172, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17307, EN.Certificate.DegreeTransfer.P006.m2015), (EN.Certificate.SharedKeys.v17373, EN.Certificate.DegreeTransfer.P006.m2016), (EN.Certificate.SharedKeys.v19572, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19566, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m2017), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m2018), (EN.Certificate.SharedKeys.v20191, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20458, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21382, EN.Certificate.DegreeTransfer.P006.m1972)]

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
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-20917) 4194304, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04299, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v16884, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16983, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v16995, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17265, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18850, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18903, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18903, EN.Certificate.DegreeTransfer.P006.m2020), (EN.Certificate.SharedKeys.v19371, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19067, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19167, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19566, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20834, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19072, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19572, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19172, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20834, EN.Certificate.DegreeTransfer.P006.m2021), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m2017), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m2022), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m2018), (EN.Certificate.SharedKeys.v21111, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2023), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21296, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m2024), (EN.Certificate.SharedKeys.v21382, EN.Certificate.DegreeTransfer.P006.m1972)]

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

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-20917) 4194304, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04299, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v16884, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16983, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v16995, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17265, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18850, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18903, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18903, EN.Certificate.DegreeTransfer.P006.m2020), (EN.Certificate.SharedKeys.v19371, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19067, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19167, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19566, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20834, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19072, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19572, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19172, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20834, EN.Certificate.DegreeTransfer.P006.m2021), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m2017), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m2022), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m2018), (EN.Certificate.SharedKeys.v21111, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2023), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21296, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m2024), (EN.Certificate.SharedKeys.v21382, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (22697) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04298, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v17043, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17307, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17373, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19067, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19167, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19566, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19072, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19172, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19572, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20834, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20130, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20191, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20191, EN.Certificate.DegreeTransfer.P006.m2025), (EN.Certificate.SharedKeys.v20458, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21111, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2023), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21111, EN.Certificate.DegreeTransfer.P006.m2026), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21296, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m2024), (EN.Certificate.SharedKeys.v21382, EN.Certificate.DegreeTransfer.P006.m1972)]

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
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (22697) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04298, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v17043, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17307, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17373, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19067, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19167, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19566, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19687, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19072, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19172, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19572, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19693, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20834, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20869, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20966, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21009, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20130, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20191, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20191, EN.Certificate.DegreeTransfer.P006.m2025), (EN.Certificate.SharedKeys.v20458, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21111, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2023), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21111, EN.Certificate.DegreeTransfer.P006.m2026), (EN.Certificate.SharedKeys.v21152, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21146, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21269, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21296, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21342, EN.Certificate.DegreeTransfer.P006.m2024), (EN.Certificate.SharedKeys.v21382, EN.Certificate.DegreeTransfer.P006.m1972)]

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-654367) 33554432, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01650, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04307, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04434, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06562, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06952, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06576, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06958, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09289, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09454, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07670, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07973, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10556, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10849, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10563, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10856, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11592, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11747, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (450571) 16777216, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01655, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04196, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04434, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05788, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06952, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05795, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06958, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08521, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09454, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07348, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07973, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10155, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10849, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10162, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10856, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11418, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11747, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2157287) 67108864, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01649, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05350, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05788, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06562, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06952, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08427, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08521, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09289, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09454, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09923, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10155, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10556, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10849, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11193, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11418, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11592, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11747, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1256343) 67108864, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01648, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05364, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05795, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06576, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06958, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08427, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08521, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09289, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09454, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09930, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10162, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10563, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10856, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11193, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11418, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11592, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11747, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (48719) 16777216, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01647, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07147, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07348, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07670, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07973, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09923, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10155, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10556, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10849, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09930, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10162, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10563, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10856, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11193, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11418, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11592, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11747, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1179413) 67108864, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04307, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16056, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16105, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16984, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17266, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17271, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18904, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19372, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17151, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17371, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19166, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19686, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19173, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19694, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20870, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21010, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17311, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17378, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19579, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19700, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19581, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19702, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20973, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21013, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20189, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20452, EN.Certificate.DegreeTransfer.P006.m2027), (EN.Certificate.SharedKeys.v21145, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21268, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21153, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21273, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21343, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21383, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (223157) 67108864, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04306, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16059, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16105, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17000, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17266, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17001, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17271, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18908, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19372, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17305, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17371, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19565, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19686, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19573, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19694, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20967, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21010, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17157, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17378, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19178, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19700, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19180, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19702, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20872, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21013, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20184, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20452, EN.Certificate.DegreeTransfer.P006.m2027), (EN.Certificate.SharedKeys.v21149, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21268, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21151, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21273, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21345, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21383, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-9257) 1048576, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04305, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16885, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16984, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17000, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17266, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18851, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18904, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18908, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19372, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19066, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19166, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19565, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19686, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20835, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20870, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20967, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21010, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19078, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19579, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19178, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19700, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20840, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20973, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20872, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21013, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21110, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21145, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21149, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21268, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21297, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21343, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21345, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21383, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-139899) 8388608, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04304, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16890, EN.Certificate.DegreeTransfer.P006.m2003), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17001, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17271, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18851, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18904, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18908, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19372, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19073, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19173, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19573, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19694, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20835, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20870, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20967, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21010, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19080, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19581, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19180, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19702, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20840, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20973, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20872, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21013, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21118, EN.Certificate.DegreeTransfer.P006.m2026), (EN.Certificate.SharedKeys.v21153, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21151, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21273, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21297, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21343, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21345, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21383, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2309947) 67108864, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04303, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17041, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17151, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17305, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17371, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19066, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19166, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19565, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19686, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19073, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19173, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19573, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19694, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20835, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20870, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20967, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21010, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20124, EN.Certificate.DegreeTransfer.P006.m2028), (EN.Certificate.SharedKeys.v20189, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20184, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20452, EN.Certificate.DegreeTransfer.P006.m2027), (EN.Certificate.SharedKeys.v21110, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21145, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21149, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21268, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21118, EN.Certificate.DegreeTransfer.P006.m2026), (EN.Certificate.SharedKeys.v21153, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21151, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21273, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21297, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21343, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21345, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21383, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (933447) 33554432, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04302, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17047, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17311, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17157, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17378, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19078, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19579, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19178, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19700, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19080, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19581, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19180, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19702, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20840, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20973, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20872, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21013, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20124, EN.Certificate.DegreeTransfer.P006.m2028), (EN.Certificate.SharedKeys.v20189, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20184, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20452, EN.Certificate.DegreeTransfer.P006.m2027), (EN.Certificate.SharedKeys.v21110, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21145, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21149, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21268, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21118, EN.Certificate.DegreeTransfer.P006.m2026), (EN.Certificate.SharedKeys.v21153, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21151, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21273, EN.Certificate.DegreeTransfer.P006.m2019), (EN.Certificate.SharedKeys.v21297, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21343, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21345, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21383, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (10121) 67108864, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01634, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04184, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04428, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05783, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06945, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05783, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06945, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08516, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09442, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07329, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07953, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10143, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10143, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11398, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11735, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2794307) 67108864, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01630, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04312, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04428, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06555, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06945, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06555, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06945, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09276, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09442, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07652, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07953, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10535, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10535, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11580, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11735, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (4441) 4194304, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01629, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05343, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05783, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06555, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06945, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08421, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08516, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09276, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09442, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v09909, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10143, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10535, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11173, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11398, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11580, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11735, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (4441) 4194304, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-425159) 33554432, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01628, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07133, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07329, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07652, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07953, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09909, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10143, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10535, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09909, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10143, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10535, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10830, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11173, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11398, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11580, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11735, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-546763) 67108864, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04313, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16057, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16106, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16999, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17273, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16999, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17273, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18907, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19375, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20871, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21011, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17313, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17384, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19595, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19595, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20988, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21024, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20181, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21344, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21384, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-48791) 33554432, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04312, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16064, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16106, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17273, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17273, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18916, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19375, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17309, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21011, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17159, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17384, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19188, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19188, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20880, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21024, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21384, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (132103) 16777216, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04311, EN.Certificate.DegreeTransfer.P006.m2006), (EN.Certificate.SharedKeys.v16892, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16999, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17273, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18854, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18907, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18916, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19375, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20839, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20871, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21011, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19088, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19595, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19188, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20850, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20988, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20880, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21024, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21298, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21344, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21384, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (132103) 16777216, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-433809) 33554432, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04310, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17045, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17309, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20839, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20871, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20971, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21011, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20121, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20181, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21298, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21344, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21384, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-457391) 33554432, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04309, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17049, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17313, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17159, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17384, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19088, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19595, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19188, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19088, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19595, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19188, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19716, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20850, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20988, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20880, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21024, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20121, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20181, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21298, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21344, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21384, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-894571) 67108864, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04317, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16060, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16107, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17274, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17274, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18909, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19376, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17156, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17377, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20873, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17310, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17377, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20974, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20183, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20451, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21385, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-894571) 67108864, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04317, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16060, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16107, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17274, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17274, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18909, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19376, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17156, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17377, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20873, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17310, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17377, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20974, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20183, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20451, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21385, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2238035) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04316, EN.Certificate.DegreeTransfer.P006.m1973), (EN.Certificate.SharedKeys.v16893, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17274, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18855, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18909, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18909, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19376, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19079, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20841, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20873, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20974, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19079, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20841, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20974, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20873, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21117, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21299, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21385, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2238035) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (545953) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04315, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v17046, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17156, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17310, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17377, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19079, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19079, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20841, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20873, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20974, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20123, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20183, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20183, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20451, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21117, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21117, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21299, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21385, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (545953) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04315, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v17046, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17156, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17310, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17377, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19079, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19079, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19179, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19580, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19701, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20841, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20873, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20974, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21014, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20123, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20183, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20183, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20451, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21117, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21117, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21150, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21272, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21299, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21346, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21385, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1615055) 33554432, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01709, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04452, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07716, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11175, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11582, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11792, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-671039) 33554432, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01708, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04364, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04452, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07826, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11234, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11582, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11825, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (660893) 33554432, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01707, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07412, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07716, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07826, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08072, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10932, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10932, EN.Certificate.DegreeTransfer.P002.m0871), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11763, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11792, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11825, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2963293) 67108864, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01706, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07444, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10932, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10961, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11175, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11234, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11582, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11763, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11792, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11825, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2963293) 67108864, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (845521) 67108864, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19275, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20898, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17488, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20283, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21205, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21320, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21403, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21468, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1215949472044179416123901766741573135) 48576533260022579878717058408018608128, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04322, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16089, EN.Certificate.DegreeTransfer.P006.m2061), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19736, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21026, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20463, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21320, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21434, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21468, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1220151447028433370000229430114839681) 16192177753340859959572352802672869376, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04321, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17056, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17321, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20882, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20898, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21026, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20205, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20283, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20463, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21167, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21167, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21386, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21403, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21434, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21468, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1878151) 67108864, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P006.m2085), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P006.m2086), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19207, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19275, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19736, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20882, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20898, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21026, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21167, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21205, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21320, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21386, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21403, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21434, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21468, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1878151) 67108864, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-483670517131574877056673932338378855) 12144133315005644969679264602004652032, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04319, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17456, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17488, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20205, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20283, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20463, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21167, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21167, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21275, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21205, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21320, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21386, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21403, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21434, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21468, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-417871) 16777216, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01725, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04457, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07729, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07729, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11127, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11537, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08117, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11798, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5776827) 67108864, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01724, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04370, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04457, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11207, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11537, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08117, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11830, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1779585) 67108864, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01723, EN.Certificate.DegreeTransfer.P002.m0866), (EN.Certificate.SharedKeys.v07419, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07729, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07833, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10938, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11127, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11207, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11537, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10945, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11768, EN.Certificate.DegreeTransfer.P002.m0867), (EN.Certificate.SharedKeys.v11798, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11830, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1779585) 67108864, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-711775) 8388608, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01722, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07450, EN.Certificate.DegreeTransfer.P002.m0868), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08117, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v10945, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v10945, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11768, EN.Certificate.DegreeTransfer.P002.m0867), (EN.Certificate.SharedKeys.v11798, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11830, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (607125) 16777216, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19267, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17400, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20899, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17489, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21196, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20297, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21404, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21469, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-742492890898164951086163426069176935) 6928187166872959493434445777785061376, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04328, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16090, EN.Certificate.DegreeTransfer.P006.m2061), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17400, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21027, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21276, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2092), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21435, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21469, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1932533) 67108864, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04327, EN.Certificate.DegreeTransfer.P006.m2093), (EN.Certificate.SharedKeys.v17057, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17322, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19199, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19267, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19200, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20883, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20899, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21027, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20207, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21168, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21196, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21276, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2094), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2092), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21387, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21404, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21435, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21469, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1932533) 67108864, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1037687) 8388608, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04326, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17063, EN.Certificate.DegreeTransfer.P006.m2095), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17329, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17400, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19200, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19200, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20883, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20899, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21027, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20219, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20297, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2094), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2092), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21387, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21404, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21435, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21469, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_254_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2198969) 67108864, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04325, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17457, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17489, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20207, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20207, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21168, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21196, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21276, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20219, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20297, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2094), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2092), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21387, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21404, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21435, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21469, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows03056
end
