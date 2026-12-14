module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P026

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-184209) 8388608, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03521, EN.Certificate.DegreeTransfer.P000.m0231), (EN.Certificate.SharedKeys.v09318, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13802, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11595, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15240, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15250, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15609, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-142703) 16777216, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03544, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08484, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11837, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (263235) 33554432, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03540, EN.Certificate.DegreeTransfer.P000.m0234), (EN.Certificate.SharedKeys.v09197, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11500, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11837, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (263235) 33554432, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03540, EN.Certificate.DegreeTransfer.P000.m0234), (EN.Certificate.SharedKeys.v09197, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11500, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11837, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-20247) 2097152, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03537, EN.Certificate.DegreeTransfer.P000.m0231), (EN.Certificate.SharedKeys.v09325, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11601, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-20247) 2097152, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03537, EN.Certificate.DegreeTransfer.P000.m0231), (EN.Certificate.SharedKeys.v09325, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13701, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11601, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15244, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15576, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1949625) 67108864, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03557, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08489, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v14887, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-155161) 67108864, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13682, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14887, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-541789) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03549, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09304, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13809, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-155161) 67108864, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13682, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14887, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0225), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-541789) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03549, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09304, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13708, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13809, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15183, EN.Certificate.DegreeTransfer.P000.m0230), (EN.Certificate.SharedKeys.v15527, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0235), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-324285) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2309119) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-403435) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03567, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09311, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-607111) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03564, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09244, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14913, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13755, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15533, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-57897) 1048576, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03562, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09331, EN.Certificate.DegreeTransfer.P000.m0242), (EN.Certificate.SharedKeys.v11381, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v13814, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v15009, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15540, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11563, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15233, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15621, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15807, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3846131) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03597, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08507, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11294, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11320, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11853, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v14934, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v14974, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11388, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15553, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1326945) 33554432, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03592, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09210, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11294, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11853, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13687, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14934, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15158, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13715, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15553, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15815, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4112211) 33554432, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03588, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09237, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11320, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11505, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11853, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13649, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14974, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15158, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13748, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15553, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15815, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5061815) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03585, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09251, EN.Certificate.DegreeTransfer.P000.m0243), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13687, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v14934, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13649, EN.Certificate.DegreeTransfer.P000.m0228), (EN.Certificate.SharedKeys.v14974, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15158, EN.Certificate.DegreeTransfer.P000.m0222), (EN.Certificate.SharedKeys.v15546, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11570, EN.Certificate.DegreeTransfer.P000.m0244), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15815, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5510617) 33554432, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03583, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09338, EN.Certificate.DegreeTransfer.P000.m0242), (EN.Certificate.SharedKeys.v11388, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v13715, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v14948, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v13748, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v14981, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15169, EN.Certificate.DegreeTransfer.P000.m0224), (EN.Certificate.SharedKeys.v15553, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11570, EN.Certificate.DegreeTransfer.P000.m0244), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15219, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15596, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15190, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15614, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15815, EN.Certificate.DegreeTransfer.P000.m0226), (EN.Certificate.SharedKeys.v15868, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2217477) 67108864, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03612, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08523, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-20397) 4194304, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0246), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-843075) 33554432, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0246), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-20397) 4194304, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15045, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0246), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-843075) 33554432, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P000.m0237), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P000.m0229), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0246), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15197, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15677, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15798, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3032857) 33554432, #[(⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03627, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08528, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0211), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0247), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5528995) 67108864, #[(⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0246), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2973143) 33554432, #[(⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03620, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v09352, EN.Certificate.DegreeTransfer.P000.m0227), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P000.m0205), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0248), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0247), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0246), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0214), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3925097) 67108864, #[(⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P000.m0231), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3925097) 67108864, #[(⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P000.m0231), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P000.m0232), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15050, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0238), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0236), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15645, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P000.m0233), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15152, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15209, EN.Certificate.DegreeTransfer.P000.m0241), (EN.Certificate.SharedKeys.v15683, EN.Certificate.DegreeTransfer.P000.m0217), (EN.Certificate.SharedKeys.v15802, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1447657) 16777216, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03638, EN.Certificate.DegreeTransfer.P000.m0202), (EN.Certificate.SharedKeys.v08534, EN.Certificate.DegreeTransfer.P000.m0203), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0249), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0207), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0209), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0250), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0213), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0251), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P000.m0215), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0252), (EN.Certificate.SharedKeys.v15884, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1287539) 33554432, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P000.m0253), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0254), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0251), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15812, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15884, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1287539) 33554432, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P000.m0253), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0254), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0251), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15812, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15884, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1287539) 33554432, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P000.m0253), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0254), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0251), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15812, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15884, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1287539) 33554432, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P000.m0253), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P000.m0219), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P000.m0204), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P000.m0220), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P000.m0206), (EN.Certificate.SharedKeys.v13656, EN.Certificate.DegreeTransfer.P000.m0221), (EN.Certificate.SharedKeys.v15064, EN.Certificate.DegreeTransfer.P000.m0208), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0245), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0210), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0223), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0212), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0254), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0251), (EN.Certificate.SharedKeys.v15162, EN.Certificate.DegreeTransfer.P000.m0239), (EN.Certificate.SharedKeys.v15663, EN.Certificate.DegreeTransfer.P000.m0216), (EN.Certificate.SharedKeys.v15812, EN.Certificate.DegreeTransfer.P000.m0240), (EN.Certificate.SharedKeys.v15884, EN.Certificate.DegreeTransfer.P000.m0218)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1450791) 16777216, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P000.m0255), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15819, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1450791) 16777216, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P000.m0255), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15819, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2639241) 33554432, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03645, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09456, EN.Certificate.DegreeTransfer.P000.m0273), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-550689) 16777216, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15819, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-550689) 16777216, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03642, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v12198, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15260, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v14301, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15699, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14389, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15565, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15819, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15694, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15887, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1496029) 33554432, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03661, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09364, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11908, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15571, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0286), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-882995) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03657, EN.Certificate.DegreeTransfer.P000.m0287), (EN.Certificate.SharedKeys.v09382, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11655, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11908, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0286), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-882995) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03657, EN.Certificate.DegreeTransfer.P000.m0287), (EN.Certificate.SharedKeys.v09382, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11611, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11655, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11908, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0286), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-756919) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03654, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v12204, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14394, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15571, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0286), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-756919) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03654, EN.Certificate.DegreeTransfer.P000.m0281), (EN.Certificate.SharedKeys.v12204, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14109, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v14150, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15314, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15704, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14394, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15571, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0286), (EN.Certificate.SharedKeys.v15603, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15848, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15891, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-198991) 33554432, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1107171) 33554432, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1537983) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03671, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09461, EN.Certificate.DegreeTransfer.P000.m0273), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-33455) 4194304, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03668, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12155, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15264, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14261, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15709, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1558363) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03666, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12210, EN.Certificate.DegreeTransfer.P000.m0293), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v14157, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15271, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v14307, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15345, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15716, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v14361, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15520, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15582, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15822, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15670, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15843, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15861, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15896, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1927553) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P000.m0255), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11630, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11918, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15278, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15320, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15728, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15828, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P000.m0271)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1927553) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03696, EN.Certificate.DegreeTransfer.P000.m0255), (EN.Certificate.SharedKeys.v09395, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11630, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11918, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15278, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v15320, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15728, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15828, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1785957) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03692, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09419, EN.Certificate.DegreeTransfer.P000.m0273), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11660, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11918, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14089, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15320, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15320, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14196, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15728, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1950455) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03689, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12168, EN.Certificate.DegreeTransfer.P000.m0294), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14136, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15278, EN.Certificate.DegreeTransfer.P000.m0261), (EN.Certificate.SharedKeys.v14089, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15320, EN.Certificate.DegreeTransfer.P000.m0262), (EN.Certificate.SharedKeys.v15320, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15722, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14368, EN.Certificate.DegreeTransfer.P000.m0295), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15828, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7611649) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03687, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12217, EN.Certificate.DegreeTransfer.P000.m0293), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v14164, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15282, EN.Certificate.DegreeTransfer.P000.m0265), (EN.Certificate.SharedKeys.v14196, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0266), (EN.Certificate.SharedKeys.v15331, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15728, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v14368, EN.Certificate.DegreeTransfer.P000.m0295), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15589, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15828, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15559, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0270), (EN.Certificate.SharedKeys.v15857, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15905, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2671129) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P000.m0271)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-543599) 16777216, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P000.m0287), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-543599) 16777216, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03708, EN.Certificate.DegreeTransfer.P000.m0287), (EN.Certificate.SharedKeys.v09468, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11750, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2041575) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03705, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12137, EN.Certificate.DegreeTransfer.P000.m0282), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v14241, EN.Certificate.DegreeTransfer.P000.m0275), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15402, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15738, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P000.m0271)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1802355) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03703, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v12223, EN.Certificate.DegreeTransfer.P000.m0293), (EN.Certificate.SharedKeys.v14171, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v14314, EN.Certificate.DegreeTransfer.P000.m0277), (EN.Certificate.SharedKeys.v15359, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15412, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15779, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v14327, EN.Certificate.DegreeTransfer.P000.m0284), (EN.Certificate.SharedKeys.v15509, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15632, EN.Certificate.DegreeTransfer.P000.m0279), (EN.Certificate.SharedKeys.v15832, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15875, EN.Certificate.DegreeTransfer.P000.m0298), (EN.Certificate.SharedKeys.v15911, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-320535) 16777216, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03726, EN.Certificate.DegreeTransfer.P000.m0272), (EN.Certificate.SharedKeys.v09408, EN.Certificate.DegreeTransfer.P000.m0256), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P000.m0258), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0260), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0296), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0264), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0297), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15515, EN.Certificate.DegreeTransfer.P000.m0268), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0292), (EN.Certificate.SharedKeys.v15916, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2060251) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03722, EN.Certificate.DegreeTransfer.P000.m0287), (EN.Certificate.SharedKeys.v09475, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15916, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2060251) 67108864, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03722, EN.Certificate.DegreeTransfer.P000.m0287), (EN.Certificate.SharedKeys.v09475, EN.Certificate.DegreeTransfer.P000.m0288), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P000.m0257), (EN.Certificate.SharedKeys.v11756, EN.Certificate.DegreeTransfer.P000.m0274), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P000.m0259), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0283), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0290), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0276), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0263), (EN.Certificate.SharedKeys.v14268, EN.Certificate.DegreeTransfer.P000.m0289), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0291), (EN.Certificate.SharedKeys.v15406, EN.Certificate.DegreeTransfer.P000.m0278), (EN.Certificate.SharedKeys.v15749, EN.Certificate.DegreeTransfer.P000.m0267), (EN.Certificate.SharedKeys.v15652, EN.Certificate.DegreeTransfer.P000.m0285), (EN.Certificate.SharedKeys.v15838, EN.Certificate.DegreeTransfer.P000.m0269), (EN.Certificate.SharedKeys.v15879, EN.Certificate.DegreeTransfer.P000.m0280), (EN.Certificate.SharedKeys.v15916, EN.Certificate.DegreeTransfer.P000.m0271)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01392
end
