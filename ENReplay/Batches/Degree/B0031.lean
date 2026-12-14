module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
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
public import EN.Certificate.ReplayMin.Minimum2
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00252 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3946371) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00261, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00844, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01261, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01390, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02183, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01926, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02186, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02753, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03078, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00252 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5706043) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00255, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01057, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01390, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01919, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02183, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02550, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02753, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02760, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03078, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5996245) 33554432, #[(⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01072, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03921, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04244, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05100, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05856, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05434, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06283, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08273, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08760, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06016, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06324, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08587, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08793, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09566, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09730, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10007, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10202, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6775121) 67108864, #[(⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01071, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03940, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04244, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05155, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05856, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05986, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06283, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08569, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08760, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05464, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06324, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08286, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08793, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09597, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09730, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10020, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10202, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (46197) 8388608, #[(⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01070, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04725, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05100, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05155, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05856, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07028, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08273, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08569, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08760, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07066, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08587, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08286, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08793, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09776, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10007, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10020, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10202, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1114899) 67108864, #[(⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01069, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04953, EN.Certificate.DegreeTransfer.P002.m0649), (EN.Certificate.SharedKeys.v05434, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05986, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06283, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07028, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08273, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08569, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08760, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09506, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09566, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09597, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09730, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09776, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10007, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10020, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10202, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01067 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7075631) 33554432, #[(⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01068, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04983, EN.Certificate.DegreeTransfer.P001.m0639), (EN.Certificate.SharedKeys.v06016, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05464, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06324, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07066, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08587, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08286, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08793, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09506, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09566, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09597, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09730, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09776, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10007, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10020, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10202, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (386519) 33554432, #[(⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03921, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15967, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16037, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16286, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16471, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16336, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16560, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17685, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17800, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16732, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18131, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18229, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16732, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18131, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18229, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19389, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19451, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20023, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20095, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20125, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20197, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20267, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20354, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (5351323) 67108864, #[(⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03920, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16018, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16037, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16419, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16471, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16512, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16560, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17771, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17800, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16906, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18436, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18618, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16906, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18436, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18618, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18975, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19451, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20056, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20095, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20158, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20197, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20306, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20354, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1890815) 67108864, #[(⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03919, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16218, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16286, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16419, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16471, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17656, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17685, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17771, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17800, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18059, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18131, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18436, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19024, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18059, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18131, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18436, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19024, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20003, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20023, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20056, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20095, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20228, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20267, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20306, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20354, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1777571) 33554432, #[(⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03918, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16246, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16336, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16512, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16560, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17656, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17685, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17771, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17800, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18205, EN.Certificate.DegreeTransfer.P004.m1589), (EN.Certificate.SharedKeys.v18229, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18618, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19024, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18205, EN.Certificate.DegreeTransfer.P004.m1590), (EN.Certificate.SharedKeys.v18229, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18618, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19024, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20107, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20125, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20158, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20197, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20228, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20267, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20306, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20354, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03916 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-359071) 67108864, #[(⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03917, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16682, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16732, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16906, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16952, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18059, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18131, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18436, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18526, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18205, EN.Certificate.DegreeTransfer.P004.m1589), (EN.Certificate.SharedKeys.v18229, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18618, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18648, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19024, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19069, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19513, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19568, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18927, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19389, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18975, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19451, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20003, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20023, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20056, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20095, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20107, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20125, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20158, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20197, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20228, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20267, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20306, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20354, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-359071) 67108864, #[(⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1387853) 8388608, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[0, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00003, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00037, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00078, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3070777) 33554432, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00021, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00078, EN.Certificate.DegreeTransfer.P001.m0443)]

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12285) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00038, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00127, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00290, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00414, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00596, EN.Certificate.DegreeTransfer.P001.m0447)]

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

end EN.Certificate.ReplayDegreeRows.Rows01984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3524545) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00029, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00241, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00414, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00482, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00596, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1373923) 16777216, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00170, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00290, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00482, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00596, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-450069) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00247, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00820, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01255, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01386, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02162, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01965, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02250, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02735, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03067, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (48311) 2097152, #[(⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 58, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00240, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01092, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01386, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01914, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02162, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02523, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02735, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02776, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03067, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6122941) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00243, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00868, EN.Certificate.DegreeTransfer.P002.m0641), (EN.Certificate.SharedKeys.v01255, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01914, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02162, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01416, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02250, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02776, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03067, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00238 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (3356155) 33554432, #[(⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00239, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01005, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01965, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01416, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02250, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02523, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02735, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02776, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03067, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-749171) 8388608, #[(⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01093, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03928, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04250, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05149, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05869, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05453, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08278, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06029, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06366, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08648, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08905, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09580, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10014, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1319661) 33554432, #[(⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01092, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03965, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04250, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05197, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05869, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v06004, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08575, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05469, EN.Certificate.DegreeTransfer.P004.m1599), (EN.Certificate.SharedKeys.v06366, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08334, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08905, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09604, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1294921) 33554432, #[(⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01091, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04744, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05149, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05197, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05869, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07094, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08278, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08575, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07073, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08648, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08334, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08905, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09793, EN.Certificate.DegreeTransfer.P005.m1600), (EN.Certificate.SharedKeys.v10014, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2616107) 67108864, #[(⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01090, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04974, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05453, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06004, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07094, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08278, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08575, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09494, EN.Certificate.DegreeTransfer.P002.m0648), (EN.Certificate.SharedKeys.v09580, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09604, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09793, EN.Certificate.DegreeTransfer.P005.m1600), (EN.Certificate.SharedKeys.v10014, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01088 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2060989) 33554432, #[(⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01089, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04939, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06029, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05469, EN.Certificate.DegreeTransfer.P004.m1599), (EN.Certificate.SharedKeys.v06366, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07073, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08648, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08334, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08905, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09494, EN.Certificate.DegreeTransfer.P002.m0648), (EN.Certificate.SharedKeys.v09580, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09604, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09793, EN.Certificate.DegreeTransfer.P005.m1600), (EN.Certificate.SharedKeys.v10014, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2216971) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00037, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00126, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00289, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00411, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2741103) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00289, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6878987) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00235, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00411, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-537153) 33554432, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00127, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00727, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v00877, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00942, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01521, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00947, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01523, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3909287) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00115, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00812, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00947, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01275, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01523, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01375, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (7053) 262144, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00120, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00750, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00877, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01273, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01521, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01275, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01523, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00114 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-232603) 8388608, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00117, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00803, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00942, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01273, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01521, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01375, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4551) 2097152, #[(⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00820, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03814, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04026, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04102, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04599, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04784, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05306, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05585, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06511, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04818, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05341, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05620, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06553, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07158, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07531, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07682, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08044, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-610433) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00811, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03927, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04102, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04517, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04599, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05414, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05585, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06259, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06511, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05452, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05620, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06301, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06553, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07598, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07682, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07844, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08044, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2411375) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00815, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03885, EN.Certificate.DegreeTransfer.P004.m1595), (EN.Certificate.SharedKeys.v04026, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04517, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04599, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05014, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05306, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06259, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06511, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05046, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05341, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06301, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06553, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07441, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07531, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07844, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08044, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1748997) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00810, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04697, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04784, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05014, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05306, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05414, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05585, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06259, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06511, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07040, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07158, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07441, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07531, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07598, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07682, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07844, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08044, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00808 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (409121) 33554432, #[(⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00809, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04729, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04818, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05046, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05341, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05452, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05620, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06301, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06553, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07040, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07158, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07441, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07531, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07598, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07682, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07844, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08044, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-108735) 2097152, #[(⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03928, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15968, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16038, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16293, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16473, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16339, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17686, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16722, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16941, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18134, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18529, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18231, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19070, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16734, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16954, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18140, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18536, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18237, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19395, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19457, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20024, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20096, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20127, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20268, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20355, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-283353) 8388608, #[(⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03927, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16019, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16038, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16421, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16473, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16515, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17772, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16896, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16941, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18439, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18529, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16908, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16954, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18446, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18536, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18620, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18977, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19457, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20057, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20096, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20355, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1721529) 67108864, #[(⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03926, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16219, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16293, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16421, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16473, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17657, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17686, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17772, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18062, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18134, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18439, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18529, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19025, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19070, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18068, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18140, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18446, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18536, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19032, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20004, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20024, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20057, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20096, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20268, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20355, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-128475) 4194304, #[(⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03925, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16249, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16339, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16515, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17657, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17686, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17772, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18200, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18231, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19025, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19070, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18207, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18237, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18620, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19032, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20109, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20127, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20268, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20355, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-140035) 67108864, #[(⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03924, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16673, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16722, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16896, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16941, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18062, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18134, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18439, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18529, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18200, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18231, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19025, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19070, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18929, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19395, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18977, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19457, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20004, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20024, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20057, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20096, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20109, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20127, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20268, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20355, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03922 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (299293) 67108864, #[(⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03923, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16684, EN.Certificate.DegreeTransfer.P004.m1598), (EN.Certificate.SharedKeys.v16734, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16908, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16954, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18068, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18140, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18446, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18536, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18207, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18237, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18620, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19032, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19077, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19522, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19577, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18929, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19395, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18977, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19457, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20004, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20024, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20057, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20096, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20109, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20127, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20268, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20355, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-11997061) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00062, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00150, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00348, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00348, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00623, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00200, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00348, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00502, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00623, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00138 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (42003) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00151, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00738, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v00905, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00905, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01542, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00961, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01560, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01560, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01792, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00138 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-890211) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00139, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00830, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00961, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01312, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01560, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01312, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01560, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01711, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01792, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00138 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-341625) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00142, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00766, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00905, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01294, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01542, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01312, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01560, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01711, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01792, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-341625) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-37655) 2097152, #[(⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 923, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00836, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03820, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04032, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04107, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04604, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04797, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05313, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05592, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04797, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05313, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05592, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07164, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07537, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07688, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08050, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-366307) 16777216, #[(⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 956, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00829, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03933, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04107, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04522, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04604, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05426, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05592, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06266, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05426, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05592, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06266, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07604, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07688, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07850, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08050, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (58653) 4194304, #[(⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 954, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00832, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03890, EN.Certificate.DegreeTransfer.P004.m1595), (EN.Certificate.SharedKeys.v04032, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04522, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04604, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05021, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05313, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06266, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05021, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05313, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06266, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07447, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07537, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07850, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08050, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00827 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (142425) 8388608, #[(⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00828, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04709, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04797, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05021, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05313, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05426, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05592, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06266, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06518, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07046, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07164, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07447, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07537, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07604, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07688, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07850, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08050, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (142425) 8388608, #[(⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3411779) 16777216, #[(⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03934, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15969, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16039, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16294, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16474, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16340, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17687, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16725, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16943, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18135, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16725, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16943, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18135, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19396, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19458, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20025, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20097, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20128, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20269, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20356, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1556569) 8388608, #[(⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03933, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16020, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16039, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16422, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16474, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16516, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17773, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16898, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16943, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18440, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16898, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16943, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18440, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18978, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19458, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20058, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20097, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20160, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20356, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (643679) 16777216, #[(⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03932, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16220, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16294, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16422, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16474, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17658, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17687, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17773, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18063, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18135, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18440, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18063, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18135, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18440, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20005, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20025, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20058, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20097, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20230, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20269, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20356, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-779497) 4194304, #[(⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03931, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16250, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16340, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16516, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17658, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17687, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17773, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18202, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18202, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20110, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20128, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20160, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20230, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20269, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20356, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03929 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1348957) 67108864, #[(⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03930, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16675, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16725, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16898, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16943, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18063, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18135, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18440, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18530, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18202, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19026, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19515, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18930, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19396, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18978, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19458, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20005, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20025, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20058, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20097, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20110, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20128, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20160, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20230, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20269, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20356, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1348957) 67108864, #[(⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00257 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1846283) 67108864, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00263, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00857, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01267, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01928, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02192, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01407, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02198, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02769, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03081, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02032
end
