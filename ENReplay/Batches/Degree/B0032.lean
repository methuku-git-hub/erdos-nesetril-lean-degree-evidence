module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (621233) 16777216, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00258, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01071, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01935, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01407, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02198, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02548, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02755, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02769, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03081, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-900401) 16777216, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00267, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00851, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01267, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01395, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02192, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01935, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02198, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02755, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03081, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (10795255) 67108864, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00260, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01060, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01395, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01928, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02192, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02548, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02755, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02769, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03081, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1869461) 67108864, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01066, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03941, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04243, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05156, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05855, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05985, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06282, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08568, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08758, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05465, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06325, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08290, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08795, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09599, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09729, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10021, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10201, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-270655) 4194304, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01071, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03920, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04243, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05099, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05855, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05432, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06282, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08269, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08758, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06017, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06325, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08588, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08795, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09564, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09729, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10006, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10201, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-357071) 8388608, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01065, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04724, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05099, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05156, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05855, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07026, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08269, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08568, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08758, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07068, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08588, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08290, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08795, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09775, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10006, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10021, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10201, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6328141) 67108864, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01063, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04985, EN.Certificate.DegreeTransfer.P001.m0639), (EN.Certificate.SharedKeys.v06017, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05465, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06325, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07068, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08588, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08290, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08795, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09505, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09564, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09599, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09729, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09775, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10006, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10021, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10201, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01062 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1992889) 16777216, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01064, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04952, EN.Certificate.DegreeTransfer.P002.m0649), (EN.Certificate.SharedKeys.v05432, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05985, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06282, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07026, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08269, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08568, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08758, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09505, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09564, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09599, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09729, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09775, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10006, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10021, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10201, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2301) 32768, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00857, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03826, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04046, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04114, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04616, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04804, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05327, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05613, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06546, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04824, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05355, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05641, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06581, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07185, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07555, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07704, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08057, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (615759) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00848, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03940, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04114, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04529, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04616, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05440, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05613, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06294, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06546, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05464, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05641, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06329, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06581, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07620, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07704, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07857, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08057, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (7516253) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00852, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03895, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v04046, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04529, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04616, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05032, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05327, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06294, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06546, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05052, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05355, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06329, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06581, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07465, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07555, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07857, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08057, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (4710657) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00847, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04723, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04804, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05032, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05327, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05440, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05613, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06294, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06546, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07067, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07185, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07465, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07555, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07620, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07704, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07857, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08057, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00845 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2249863) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00846, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04734, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04824, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05052, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05355, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05464, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05641, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06329, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06581, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07067, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07185, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07465, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07555, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07620, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07704, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07857, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08057, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6438027) 67108864, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03941, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15970, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16040, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16295, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16475, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16342, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16567, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17689, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17806, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16726, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16945, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18136, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18532, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18236, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18656, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19075, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19575, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16735, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16956, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18141, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18538, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18241, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18662, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19081, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19582, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19383, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19445, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20028, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20098, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20132, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20200, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20270, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20357, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (398055) 8388608, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03940, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16018, EN.Certificate.DegreeTransfer.P005.m1604), (EN.Certificate.SharedKeys.v16040, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16423, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16475, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16518, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16567, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17775, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17806, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16900, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16945, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18442, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18532, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18617, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18656, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19520, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19575, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16906, EN.Certificate.DegreeTransfer.P005.m1605), (EN.Certificate.SharedKeys.v16956, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18448, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18538, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18623, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18662, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19527, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19582, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18970, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19445, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20059, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20098, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20161, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20200, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20309, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20357, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4899575) 67108864, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03939, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16221, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16295, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16423, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16475, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17659, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17689, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17775, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17806, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18064, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18136, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18442, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18532, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19030, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19075, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19520, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19575, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18069, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18141, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18448, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18538, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19036, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19081, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19527, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19582, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20008, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20028, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20059, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20098, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20231, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20270, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20309, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20357, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-396695) 8388608, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03938, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16253, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16342, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16518, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16567, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17659, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17689, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17775, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17806, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18204, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18236, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18617, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18656, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19030, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19075, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19520, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19575, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18209, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18241, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18623, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18662, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19036, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19081, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19527, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19582, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20114, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20132, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20161, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20200, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20231, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20270, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20309, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20357, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3337947) 67108864, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03937, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16676, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16726, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16900, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16945, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18064, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18136, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18442, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18532, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18204, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18236, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18617, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18656, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19030, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19075, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19520, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19575, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18922, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19383, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18970, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19445, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20008, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20028, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20059, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20098, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20114, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20132, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20161, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20200, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20231, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20270, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20309, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20357, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03935 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-178177) 16777216, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03936, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16685, EN.Certificate.DegreeTransfer.P004.m1598), (EN.Certificate.SharedKeys.v16735, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16906, EN.Certificate.DegreeTransfer.P005.m1605), (EN.Certificate.SharedKeys.v16956, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18069, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18141, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18448, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18538, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18209, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18241, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18623, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18662, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19036, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19081, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19527, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19582, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18922, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19383, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18970, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19445, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20008, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20028, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20059, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20098, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20114, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20132, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20161, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20200, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20231, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20270, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20309, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20357, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-9132547) 33554432, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01105, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03948, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04254, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05163, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05873, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v06010, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06317, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08594, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08800, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05458, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06318, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08295, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08802, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09592, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09742, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10028, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10214, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2229809) 8388608, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01106, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v03947, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04254, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05162, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05873, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05457, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06317, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08293, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08800, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06011, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06318, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08595, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08802, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09590, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09742, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10027, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10214, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-8650639) 33554432, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01104, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04749, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05162, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05163, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05873, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07086, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08293, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08594, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08800, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07088, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08595, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08295, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08802, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09797, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10027, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10028, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10214, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-15734093) 67108864, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01102, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04959, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06011, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05458, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06318, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07088, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08595, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08295, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08802, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09503, EN.Certificate.DegreeTransfer.P002.m0650), (EN.Certificate.SharedKeys.v09590, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09592, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09742, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09797, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10027, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10028, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10214, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01101 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-19541445) 67108864, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01103, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04957, EN.Certificate.DegreeTransfer.P002.m0649), (EN.Certificate.SharedKeys.v05457, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06010, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06317, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07086, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08293, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08594, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08800, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09503, EN.Certificate.DegreeTransfer.P002.m0650), (EN.Certificate.SharedKeys.v09590, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09592, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09742, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09797, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10027, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10028, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10214, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4817573) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03948, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15971, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16041, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16296, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16476, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16341, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16566, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17690, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17807, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16727, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16946, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18137, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18533, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18235, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18655, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19076, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19576, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16736, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18142, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18539, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18240, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18661, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19082, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19583, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19388, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19450, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20029, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20099, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20131, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20201, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20271, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20358, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4538825) 33554432, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03947, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16021, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16041, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16425, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16476, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16517, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16566, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17776, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17807, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16901, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16946, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18443, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18533, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18616, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18655, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19521, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19576, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16909, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18449, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18539, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18622, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18661, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19528, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19583, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18974, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19450, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20060, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20099, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20162, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20201, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20310, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20358, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1350383) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03946, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16223, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16296, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16425, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16476, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17660, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17690, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17776, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17807, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18065, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18137, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18443, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18533, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19031, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19076, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19521, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19576, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18070, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18142, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18449, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18539, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19037, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19082, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19528, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19583, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20009, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20029, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20060, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20099, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20232, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20271, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20310, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20358, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2898595) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03945, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16251, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16341, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16517, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16566, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17660, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17690, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17776, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17807, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18203, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18235, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18616, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18655, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19031, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19076, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19521, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19576, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18208, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18240, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18622, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18661, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19037, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19082, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19528, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19583, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20113, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20131, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20162, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20201, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20232, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20271, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20310, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20358, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-11837871) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03944, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16677, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16727, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16901, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16946, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18065, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18137, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18443, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18533, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18203, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18235, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18616, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18655, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19031, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19076, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19521, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19576, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18926, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19388, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18974, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19450, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20009, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20029, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20060, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20099, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20113, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20131, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20162, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20201, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20232, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20271, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20310, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20358, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03942 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (9458395) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03943, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16686, EN.Certificate.DegreeTransfer.P004.m1598), (EN.Certificate.SharedKeys.v16736, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16909, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16957, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18070, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18142, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18449, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18539, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18208, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18240, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18622, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18661, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19037, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19082, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19528, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19583, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18926, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19388, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18974, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19450, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20009, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20029, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20060, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20099, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20113, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20131, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20162, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20201, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20232, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20271, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20310, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20358, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0441), (EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00019 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-481889) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00020, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00232, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00406, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00476, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00581, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1846933) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00023, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00169, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00281, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00476, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00581, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00019 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2224939) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00033, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00121, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00281, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00406, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00581, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00119, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00399, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00021, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00216, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00399, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1674313) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00164, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01011, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01837, EN.Certificate.DegreeTransfer.P001.m0607), (EN.Certificate.SharedKeys.v01286, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02033, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02515, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02622, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02629, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03023, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-222649) 16777216, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00169, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00755, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01109, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01834, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02030, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01286, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02033, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02629, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03023, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (547983) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00172, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00751, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v01109, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01274, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02030, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01837, EN.Certificate.DegreeTransfer.P001.m0607), (EN.Certificate.SharedKeys.v02033, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02622, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03023, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00163 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1772723) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00166, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00999, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01274, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01834, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02030, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02515, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02622, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02629, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03023, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2070579) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00232, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00873, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01249, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01909, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02156, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01428, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02256, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02781, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03062, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1406213) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00227, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01016, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01972, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01428, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02256, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02517, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02721, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02781, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03062, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1263469) 33554432, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00242, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00814, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01249, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01376, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v02156, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01972, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02256, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02721, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03062, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00226 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (825487) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00229, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01080, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01376, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v01909, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02156, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v02517, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02721, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02781, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03062, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3185795) 67108864, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01011, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03954, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04214, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05177, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05826, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05972, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06261, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08542, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08716, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05484, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06388, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08319, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08893, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09605, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09710, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10035, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10182, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1369789) 67108864, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01016, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03901, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04214, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05071, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05826, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05413, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06261, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08229, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08716, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06056, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06388, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08622, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08893, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09538, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09710, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09985, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10182, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-18521) 8388608, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01010, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04698, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05071, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05177, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05826, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07012, EN.Certificate.DegreeTransfer.P005.m1607), (EN.Certificate.SharedKeys.v08229, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08542, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08716, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07041, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08622, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08319, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08893, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09759, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09985, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10035, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10182, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (551031) 33554432, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01008, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04989, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06056, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05484, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06388, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07041, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08622, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08319, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08893, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09493, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09538, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09605, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09710, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09759, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09985, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10035, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10182, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01007 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1210797) 33554432, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01009, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04940, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05413, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05972, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06261, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07012, EN.Certificate.DegreeTransfer.P005.m1607), (EN.Certificate.SharedKeys.v08229, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08542, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08716, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09493, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09538, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09605, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09710, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09759, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09985, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10035, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10182, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-696439) 8388608, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00873, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03831, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04064, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04120, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04633, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04836, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05390, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04836, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05390, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07211, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07561, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07709, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (612991) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00866, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03953, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04120, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04541, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04633, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05483, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06399, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05483, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06399, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07625, EN.Certificate.DegreeTransfer.P004.m1381), (EN.Certificate.SharedKeys.v07709, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v07863, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-51765) 2097152, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00869, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03884, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v04064, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04541, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04633, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05045, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05390, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06399, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05045, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05390, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06399, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07471, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07561, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07863, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00864 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1183645) 33554432, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00865, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04741, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04836, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05045, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05390, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05483, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06399, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06651, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07093, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07211, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07471, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07561, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07625, EN.Certificate.DegreeTransfer.P004.m1381), (EN.Certificate.SharedKeys.v07709, EN.Certificate.DegreeTransfer.P004.m1379), (EN.Certificate.SharedKeys.v07863, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1183645) 33554432, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3514059) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03954, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15972, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16042, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16298, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16478, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16576, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17694, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17820, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16738, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18145, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18251, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16738, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18145, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18251, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19380, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20030, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20133, EN.Certificate.DegreeTransfer.P005.m1608), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1404405) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03953, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16015, EN.Certificate.DegreeTransfer.P005.m1604), (EN.Certificate.SharedKeys.v16042, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16427, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16478, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16524, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16576, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17780, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17820, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16903, EN.Certificate.DegreeTransfer.P005.m1609), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18457, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18631, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16903, EN.Certificate.DegreeTransfer.P005.m1605), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18457, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18631, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18968, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20061, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20163, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20311, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (4517469) 67108864, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03952, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16224, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16298, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16427, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16478, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17661, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17694, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17780, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17820, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18073, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18145, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18457, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19050, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18073, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18145, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18457, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19050, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20010, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20030, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20061, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20233, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20311, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-473701) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03951, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16259, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16345, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16524, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16576, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17661, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17694, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17780, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17820, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18214, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18251, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18631, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19050, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18214, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18251, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18631, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19050, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20115, EN.Certificate.DegreeTransfer.P005.m1610), (EN.Certificate.SharedKeys.v20133, EN.Certificate.DegreeTransfer.P005.m1608), (EN.Certificate.SharedKeys.v20163, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20233, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20311, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03949 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-308265) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03950, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16688, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16738, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16903, EN.Certificate.DegreeTransfer.P005.m1609), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18073, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18145, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18457, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18547, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18214, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18251, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18631, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18677, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19050, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19095, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19547, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19602, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18920, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19380, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18968, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20010, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20030, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20061, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20115, EN.Certificate.DegreeTransfer.P005.m1610), (EN.Certificate.SharedKeys.v20133, EN.Certificate.DegreeTransfer.P005.m1608), (EN.Certificate.SharedKeys.v20163, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20233, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20272, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20311, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-308265) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-13642501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00141, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00329, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00338, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7297) 262144, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00049, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00190, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00338, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00490, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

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

end EN.Certificate.ReplayDegreeRows.Rows02096
end
