module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size7Part000
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-215129) 16777216, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03719, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v12162, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14345, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15916, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-215129) 16777216, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03719, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v12162, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14345, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15916, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-459185) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P000.m0255), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-459185) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03740, EN.Certificate.DegreeTransfer.P000.m0255), (EN.Certificate.SharedKeys.v09425, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2725051) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03736, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09481, EN.Certificate.DegreeTransfer.P000.m0273), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P003.m1156), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P003.m1157), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1236893) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03733, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12143, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P003.m1156), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-218851) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03731, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12229, EN.Certificate.DegreeTransfer.P000.m0293), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v14202, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v14321, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P003.m1157), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v14333, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1117513) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03753, EN.Certificate.DegreeTransfer.P003.m1158), (EN.Certificate.SharedKeys.v09432, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11706, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P003.m1159), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P003.m1160), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15853, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15925, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1117513) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03753, EN.Certificate.DegreeTransfer.P003.m1158), (EN.Certificate.SharedKeys.v09432, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11706, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P003.m1159), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P003.m1160), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15853, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15925, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2883823) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03750, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09487, EN.Certificate.DegreeTransfer.P000.m0273), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11725, EN.Certificate.DegreeTransfer.P003.m1161), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P003.m1156), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P003.m1162), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P003.m1157), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P003.m1160), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P003.m1163), (EN.Certificate.SharedKeys.v15925, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-167443) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03747, EN.Certificate.DegreeTransfer.P003.m1158), (EN.Certificate.SharedKeys.v12174, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P003.m1156), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14350, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P003.m1164), (EN.Certificate.SharedKeys.v15853, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P003.m1163), (EN.Certificate.SharedKeys.v15925, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-167443) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03747, EN.Certificate.DegreeTransfer.P003.m1158), (EN.Certificate.SharedKeys.v12174, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14095, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14183, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14275, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15352, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15381, EN.Certificate.DegreeTransfer.P003.m1156), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14350, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P003.m1164), (EN.Certificate.SharedKeys.v15853, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15658, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P003.m1163), (EN.Certificate.SharedKeys.v15925, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1226247) 33554432, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03763, EN.Certificate.DegreeTransfer.P003.m1165), (EN.Certificate.SharedKeys.v12235, EN.Certificate.DegreeTransfer.P003.m1166), (EN.Certificate.SharedKeys.v14399, EN.Certificate.DegreeTransfer.P003.m1167), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1170), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1174), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15929, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1226247) 33554432, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03763, EN.Certificate.DegreeTransfer.P003.m1165), (EN.Certificate.SharedKeys.v12235, EN.Certificate.DegreeTransfer.P003.m1166), (EN.Certificate.SharedKeys.v14399, EN.Certificate.DegreeTransfer.P003.m1167), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1170), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1174), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15929, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1182), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1183), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1184), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1185), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1186), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1187), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1188), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P003.m1189), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1190), (EN.Certificate.SharedKeys.v15929, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1182), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1183), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1184), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1185), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1186), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1187), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1188), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P003.m1189), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1190), (EN.Certificate.SharedKeys.v15929, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03760, EN.Certificate.DegreeTransfer.P003.m1182), (EN.Certificate.SharedKeys.v12271, EN.Certificate.DegreeTransfer.P003.m1183), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P003.m1184), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1185), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1186), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P003.m1187), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P003.m1188), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P003.m1189), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P003.m1190), (EN.Certificate.SharedKeys.v15929, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03767 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1391127) 67108864, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03775, EN.Certificate.DegreeTransfer.P003.m1017), (EN.Certificate.SharedKeys.v12240, EN.Certificate.DegreeTransfer.P003.m1166), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P003.m1167), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1170), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1174), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15744, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15932, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03767 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-208377) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03771, EN.Certificate.DegreeTransfer.P003.m1191), (EN.Certificate.SharedKeys.v12250, EN.Certificate.DegreeTransfer.P003.m1192), (EN.Certificate.SharedKeys.v14403, EN.Certificate.DegreeTransfer.P003.m1167), (EN.Certificate.SharedKeys.v14437, EN.Certificate.DegreeTransfer.P003.m1184), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1193), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P003.m1186), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1194), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P003.m1188), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P003.m1195), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P003.m1190), (EN.Certificate.SharedKeys.v15932, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-208377) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03767 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-106515) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03768, EN.Certificate.DegreeTransfer.P003.m1070), (EN.Certificate.SharedKeys.v12276, EN.Certificate.DegreeTransfer.P003.m1196), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P003.m1170), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1193), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P003.m1185), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P003.m1172), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P003.m1186), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14486, EN.Certificate.DegreeTransfer.P003.m1197), (EN.Certificate.SharedKeys.v15744, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P003.m1195), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P003.m1189), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P003.m1180), (EN.Certificate.SharedKeys.v15920, EN.Certificate.DegreeTransfer.P003.m1190), (EN.Certificate.SharedKeys.v15932, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-106515) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03779 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03782, EN.Certificate.DegreeTransfer.P003.m1198), (EN.Certificate.SharedKeys.v12256, EN.Certificate.DegreeTransfer.P003.m1166), (EN.Certificate.SharedKeys.v14414, EN.Certificate.DegreeTransfer.P003.m1167), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P003.m1170), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P003.m1199), (EN.Certificate.SharedKeys.v15902, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1174), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1200), (EN.Certificate.SharedKeys.v15936, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03779 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03782, EN.Certificate.DegreeTransfer.P003.m1198), (EN.Certificate.SharedKeys.v12256, EN.Certificate.DegreeTransfer.P003.m1166), (EN.Certificate.SharedKeys.v14414, EN.Certificate.DegreeTransfer.P003.m1167), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P003.m1168), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P003.m1169), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P003.m1170), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P003.m1171), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P003.m1199), (EN.Certificate.SharedKeys.v15902, EN.Certificate.DegreeTransfer.P003.m1173), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1174), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1200), (EN.Certificate.SharedKeys.v15936, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03779 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1493461) 67108864, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03780, EN.Certificate.DegreeTransfer.P003.m1017), (EN.Certificate.SharedKeys.v12282, EN.Certificate.DegreeTransfer.P003.m1201), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1174), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1194), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P003.m1175), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1202), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1176), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1188), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1177), (EN.Certificate.SharedKeys.v14460, EN.Certificate.DegreeTransfer.P003.m1203), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1178), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P003.m1195), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1179), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P003.m1189), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1200), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P003.m1204), (EN.Certificate.SharedKeys.v15936, EN.Certificate.DegreeTransfer.P003.m1181)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00004 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1563745) 67108864, #[(⟨2, 1, 0, 0, #[0, 4]⟩, 1), (⟨2, 1, 0, 0, #[0, 5]⟩, -1), (⟨3, 3, 0, 0, #[4, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00005, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00046, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00083, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00004 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3678219) 67108864, #[(⟨2, 1, 0, 0, #[0, 4]⟩, 1), (⟨2, 1, 0, 0, #[1, 4]⟩, -1), (⟨3, 3, 0, 0, #[0, 4, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00009, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00026, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00083, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00043 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-813753) 16777216, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[4, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00046, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00136, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00303, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00421, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00609, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00043 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (520649) 67108864, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00045, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00176, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00303, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00479, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00609, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00043 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1308921) 33554432, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00044, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00249, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00421, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00479, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00609, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (438167) 33554432, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00136, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00736, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00891, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00956, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00956, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-111399) 8388608, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00135, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00764, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00891, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01709, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-218849) 8388608, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00134, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00822, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00956, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01387, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01709, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-218849) 8388608, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00134, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00822, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00956, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01387, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01709, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-544393) 16777216, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00736, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03790, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v03838, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P003.m1215), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04429, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-85591) 4194304, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00735, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03799, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03838, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04452, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (167763) 33554432, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00734, EN.Certificate.DegreeTransfer.P003.m1231), (EN.Certificate.SharedKeys.v03816, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04353, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04429, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04452, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (167763) 33554432, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00734, EN.Certificate.DegreeTransfer.P003.m1231), (EN.Certificate.SharedKeys.v03816, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04353, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04429, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04452, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (167763) 33554432, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00734, EN.Certificate.DegreeTransfer.P003.m1231), (EN.Certificate.SharedKeys.v03816, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04353, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04429, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04452, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-390072518140303128521893317543) 20282409603651670423947251286016, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 63, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03790, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v15939, EN.Certificate.DegreeTransfer.P003.m1236), (EN.Certificate.SharedKeys.v15948, EN.Certificate.DegreeTransfer.P003.m1237), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1238), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1240), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1244), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1245), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1246), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1248), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1252), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1253), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1254), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1256), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1260), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1261), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1262), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1264), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16126, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16136, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_31_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-977522397979398640006241488997463055) 48576533260022579878717058408018608128, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03789, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v15941, EN.Certificate.DegreeTransfer.P003.m1268), (EN.Certificate.SharedKeys.v15948, EN.Certificate.DegreeTransfer.P003.m1237), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1270), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1272), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1245), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1274), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1276), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1253), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1278), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P004.m1280), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1261), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P004.m1282), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16130, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16136, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_31_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-130548460412933742270078136371754289) 24288266630011289939358529204009304064, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03788, EN.Certificate.DegreeTransfer.P004.m1284), (EN.Certificate.SharedKeys.v15944, EN.Certificate.DegreeTransfer.P004.m1285), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1238), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1287), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1246), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1289), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1254), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1291), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1262), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16113, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16126, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16130, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16136, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-180353) 33554432, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03788, EN.Certificate.DegreeTransfer.P004.m1284), (EN.Certificate.SharedKeys.v15944, EN.Certificate.DegreeTransfer.P004.m1285), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1238), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1287), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1246), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1289), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1254), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1291), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1262), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16113, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16126, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16130, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16136, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-180353) 33554432, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03788, EN.Certificate.DegreeTransfer.P004.m1284), (EN.Certificate.SharedKeys.v15944, EN.Certificate.DegreeTransfer.P004.m1285), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1238), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1287), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1246), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1289), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1254), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1291), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1262), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16113, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16126, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16130, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16136, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-180353) 33554432, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03788, EN.Certificate.DegreeTransfer.P004.m1284), (EN.Certificate.SharedKeys.v15944, EN.Certificate.DegreeTransfer.P004.m1285), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P003.m1238), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1287), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1246), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1289), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P003.m1254), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P004.m1291), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P003.m1262), (EN.Certificate.SharedKeys.v16108, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16113, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16126, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16130, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16136, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00066 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-45981) 33554432, #[(⟨3, 3, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[4, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00068, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00160, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00362, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00362, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00633, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00066 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1397) 16777216, #[(⟨3, 3, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00067, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00214, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00362, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00512, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00633, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00066 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1397) 16777216, #[(⟨3, 3, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00067, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00214, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00362, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00512, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00633, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-89691) 2097152, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00160, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00748, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00924, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00924, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01556, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00968, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-322955) 16777216, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00159, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00785, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00924, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01308, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01556, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01725, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-322955) 16777216, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00159, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00785, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00924, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01308, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01556, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01725, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2803951) 33554432, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00158, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00838, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00968, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01725, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (90645) 4194304, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00748, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03794, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v03848, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v03848, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04160, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v03863, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v03863, EN.Certificate.DegreeTransfer.P003.m1215), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-149583) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00747, EN.Certificate.DegreeTransfer.P004.m1293), (EN.Certificate.SharedKeys.v03805, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03848, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04078, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04160, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04457, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-149583) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00747, EN.Certificate.DegreeTransfer.P004.m1293), (EN.Certificate.SharedKeys.v03805, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03848, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04078, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04160, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04457, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-930795) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00746, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v03822, EN.Certificate.DegreeTransfer.P004.m1294), (EN.Certificate.SharedKeys.v03863, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04108, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04457, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-930795) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00746, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v03822, EN.Certificate.DegreeTransfer.P004.m1294), (EN.Certificate.SharedKeys.v03863, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04108, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04457, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-39833289520992077055415130115) 20282409603651670423947251286016, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 63, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03794, EN.Certificate.DegreeTransfer.P003.m1207), (EN.Certificate.SharedKeys.v15940, EN.Certificate.DegreeTransfer.P003.m1236), (EN.Certificate.SharedKeys.v15950, EN.Certificate.DegreeTransfer.P003.m1237), (EN.Certificate.SharedKeys.v15950, EN.Certificate.DegreeTransfer.P003.m1238), (EN.Certificate.SharedKeys.v16006, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P003.m1240), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P003.m1244), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1245), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1246), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1248), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P003.m1252), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1253), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1254), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1256), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1260), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1261), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1262), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16085, EN.Certificate.DegreeTransfer.P003.m1264), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16137, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_31_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (212372065365956861511991140857886599) 13856374333745918986868891555570122752, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03793, EN.Certificate.DegreeTransfer.P004.m1296), (EN.Certificate.SharedKeys.v15942, EN.Certificate.DegreeTransfer.P003.m1268), (EN.Certificate.SharedKeys.v15950, EN.Certificate.DegreeTransfer.P003.m1237), (EN.Certificate.SharedKeys.v15992, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16006, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1270), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1272), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1245), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1274), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1276), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1253), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1278), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1280), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1261), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1282), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16131, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16137, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_31_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (257139) 16777216, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03793, EN.Certificate.DegreeTransfer.P004.m1296), (EN.Certificate.SharedKeys.v15942, EN.Certificate.DegreeTransfer.P003.m1268), (EN.Certificate.SharedKeys.v15950, EN.Certificate.DegreeTransfer.P003.m1237), (EN.Certificate.SharedKeys.v15992, EN.Certificate.DegreeTransfer.P003.m1269), (EN.Certificate.SharedKeys.v16006, EN.Certificate.DegreeTransfer.P003.m1239), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1270), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1272), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1245), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1273), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1247), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1274), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1276), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1253), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1277), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1255), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1278), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1280), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1261), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P004.m1281), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1263), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1282), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16131, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16137, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_31_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32002967400643543121779463321623049) 6928187166872959493434445777785061376, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03792, EN.Certificate.DegreeTransfer.P004.m1297), (EN.Certificate.SharedKeys.v15945, EN.Certificate.DegreeTransfer.P004.m1298), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P003.m1240), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1270), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1299), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1248), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1274), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1300), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1256), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1278), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16071, EN.Certificate.DegreeTransfer.P004.m1301), (EN.Certificate.SharedKeys.v16085, EN.Certificate.DegreeTransfer.P003.m1264), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1282), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16131, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16137, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_31_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-309991) 67108864, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03792, EN.Certificate.DegreeTransfer.P004.m1297), (EN.Certificate.SharedKeys.v15945, EN.Certificate.DegreeTransfer.P004.m1298), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P003.m1240), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P003.m1270), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1241), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P004.m1286), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P003.m1242), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P003.m1271), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P003.m1243), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1299), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1248), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1274), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1249), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1288), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1250), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1275), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1251), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P004.m1300), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P003.m1256), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P003.m1278), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1257), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P004.m1290), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P003.m1258), (EN.Certificate.SharedKeys.v16109, EN.Certificate.DegreeTransfer.P003.m1279), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P003.m1259), (EN.Certificate.SharedKeys.v16071, EN.Certificate.DegreeTransfer.P004.m1301), (EN.Certificate.SharedKeys.v16085, EN.Certificate.DegreeTransfer.P003.m1264), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1282), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1265), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P004.m1292), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P003.m1266), (EN.Certificate.SharedKeys.v16131, EN.Certificate.DegreeTransfer.P004.m1283), (EN.Certificate.SharedKeys.v16137, EN.Certificate.DegreeTransfer.P003.m1267)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_31_3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01456
end
