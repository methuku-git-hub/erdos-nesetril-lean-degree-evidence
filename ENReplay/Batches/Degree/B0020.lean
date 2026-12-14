module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03323 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-442071) 16777216, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03330, EN.Certificate.DegreeTransfer.P000.m0148), (EN.Certificate.SharedKeys.v06849, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08153, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v11630, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11630, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14089, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14414, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13227, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14548, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-442071) 16777216, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03323 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-835315) 33554432, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03326, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v08982, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0151), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11630, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13407, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14089, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14089, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14414, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13920, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15451, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-835315) 33554432, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03323 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1022067) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03324, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12096, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13227, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13227, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14548, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13920, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0159), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13920, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15451, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15733, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-7167679) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10794, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3456467) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03345, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06966, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3242125) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13416, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-96117) 2097152, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P000.m0183), (EN.Certificate.SharedKeys.v10794, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v13416, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14419, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2733853) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13233, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13826, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15016, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15454, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2958427) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15571, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15744, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2048571) 33554432, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03363, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06973, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15744, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (99913) 8388608, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14248, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14425, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15571, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15744, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (99913) 8388608, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3964781) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03357, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12108, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13240, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14563, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13881, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15571, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15639, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15744, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3897729) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4170709) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03382, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06979, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3988321) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1159761) 16777216, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03375, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v09055, EN.Certificate.DegreeTransfer.P000.m0183), (EN.Certificate.SharedKeys.v10799, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v13426, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14254, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14431, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3190359) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14558, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v13853, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15366, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15464, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-465163) 16777216, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03403, EN.Certificate.DegreeTransfer.P000.m0148), (EN.Certificate.SharedKeys.v06882, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08175, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11655, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14437, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14568, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-465163) 16777216, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2306427) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03399, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08915, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11655, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14437, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-872721) 33554432, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03396, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v09062, EN.Certificate.DegreeTransfer.P000.m0183), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v13420, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14437, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2944491) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03394, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12114, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13267, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14568, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13833, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14045, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15458, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15755, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3122779) 33554432, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03416, EN.Certificate.DegreeTransfer.P000.m0192), (EN.Certificate.SharedKeys.v06889, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08180, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10806, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0193), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14577, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15021, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0194), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3122779) 33554432, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03416, EN.Certificate.DegreeTransfer.P000.m0192), (EN.Certificate.SharedKeys.v06889, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08180, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10806, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0193), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14577, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15021, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0194), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3803563) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03412, EN.Certificate.DegreeTransfer.P000.m0192), (EN.Certificate.SharedKeys.v08956, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10806, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13433, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0195), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15021, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15471, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0196), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3803563) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03412, EN.Certificate.DegreeTransfer.P000.m0192), (EN.Certificate.SharedKeys.v08956, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10780, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10806, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13433, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0195), (EN.Certificate.SharedKeys.v14442, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15021, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15471, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0196), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-9031433) 33554432, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03410, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12120, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13274, EN.Certificate.DegreeTransfer.P000.m0197), (EN.Certificate.SharedKeys.v14577, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15021, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13888, EN.Certificate.DegreeTransfer.P000.m0198), (EN.Certificate.SharedKeys.v15021, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v14941, EN.Certificate.DegreeTransfer.P000.m0199), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0194), (EN.Certificate.SharedKeys.v15471, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0196), (EN.Certificate.SharedKeys.v15761, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-257013) 8388608, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03437, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06896, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10787, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11667, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10818, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14447, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13253, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14573, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14934, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15377, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2488673) 33554432, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03432, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06922, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10837, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11667, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10858, EN.Certificate.DegreeTransfer.P000.m0200), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14447, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13176, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14573, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14974, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0199), (EN.Certificate.SharedKeys.v15377, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-175943) 8388608, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03428, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08963, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10787, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10837, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11667, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13436, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14447, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14934, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14974, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5981929) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03425, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v09068, EN.Certificate.DegreeTransfer.P000.m0183), (EN.Certificate.SharedKeys.v10818, EN.Certificate.DegreeTransfer.P000.m0153), (EN.Certificate.SharedKeys.v10858, EN.Certificate.DegreeTransfer.P000.m0200), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v13436, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14143, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14215, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14447, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13999, EN.Certificate.DegreeTransfer.P000.m0198), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0199), (EN.Certificate.SharedKeys.v15377, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3507231) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03423, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12049, EN.Certificate.DegreeTransfer.P000.m0201), (EN.Certificate.SharedKeys.v13253, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13176, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14573, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13860, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14934, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14974, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15324, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13999, EN.Certificate.DegreeTransfer.P000.m0198), (EN.Certificate.SharedKeys.v15026, EN.Certificate.DegreeTransfer.P000.m0161), (EN.Certificate.SharedKeys.v15002, EN.Certificate.DegreeTransfer.P000.m0199), (EN.Certificate.SharedKeys.v15377, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15474, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15766, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3050757) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3991463) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03453, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06986, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1033787) 33554432, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2395031) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P000.m0183), (EN.Certificate.SharedKeys.v10811, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11718, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v13394, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14453, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3409035) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03444, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12125, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13281, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14581, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13839, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14927, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15057, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15033, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15395, EN.Certificate.DegreeTransfer.P000.m0180), (EN.Certificate.SharedKeys.v15427, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15773, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-112573) 4194304, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-576731) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03471, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06993, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P000.m0182), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (526301) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P000.m0167), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13443, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14209, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14282, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14466, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (526301) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2131383) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14552, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15485, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-610367) 33554432, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03487, EN.Certificate.DegreeTransfer.P000.m0148), (EN.Certificate.SharedKeys.v06929, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14471, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13164, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14568, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-610367) 33554432, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-924015) 16777216, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03483, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v09082, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13449, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14471, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-924015) 16777216, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03483, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v09082, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10865, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13449, EN.Certificate.DegreeTransfer.P000.m0168), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14222, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14471, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3636755) 67108864, #[(⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03481, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12025, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13164, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13164, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14568, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13972, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0199), (EN.Certificate.SharedKeys.v15371, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15491, EN.Certificate.DegreeTransfer.P000.m0172), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15784, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-36847) 524288, #[(⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03503, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06935, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13183, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15627, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15789, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-7513117) 67108864, #[(⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03499, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v06999, EN.Certificate.DegreeTransfer.P000.m0181), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P000.m0200), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15789, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-550353) 16777216, #[(⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03495, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v08995, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13410, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15627, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15789, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-550353) 16777216, #[(⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03495, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v08995, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10844, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11743, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13410, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14228, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14288, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14475, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15627, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15789, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2145877) 67108864, #[(⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03493, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12056, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13183, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14587, EN.Certificate.DegreeTransfer.P000.m0158), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0171), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v14988, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0178), (EN.Certificate.SharedKeys.v15388, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15440, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15627, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15688, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15789, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-410849) 8388608, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P000.m0148), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-410849) 8388608, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P000.m0148), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P000.m0149), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P000.m0150), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0186), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0154), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-650249) 33554432, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-650249) 33554432, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P000.m0165), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P000.m0166), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0184), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P000.m0188), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0152), (EN.Certificate.SharedKeys.v13389, EN.Certificate.DegreeTransfer.P000.m0189), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0155), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0169), (EN.Certificate.SharedKeys.v14481, EN.Certificate.DegreeTransfer.P000.m0156), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1972825) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03509, EN.Certificate.DegreeTransfer.P000.m0174), (EN.Certificate.SharedKeys.v12132, EN.Certificate.DegreeTransfer.P000.m0175), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P000.m0157), (EN.Certificate.SharedKeys.v13383, EN.Certificate.DegreeTransfer.P000.m0176), (EN.Certificate.SharedKeys.v14593, EN.Certificate.DegreeTransfer.P000.m0179), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0170), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0185), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0190), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0160), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0177), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0187), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0199), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0162), (EN.Certificate.SharedKeys.v15422, EN.Certificate.DegreeTransfer.P000.m0191), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0163), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0173), (EN.Certificate.SharedKeys.v15794, EN.Certificate.DegreeTransfer.P000.m0164)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-106009) 67108864, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1038617) 67108864, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-178119) 67108864, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03524, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09298, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-184209) 8388608, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P000.m0231), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01328
end
