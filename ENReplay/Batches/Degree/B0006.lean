module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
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
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayMin.Minimum2

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-7234239) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00203, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00771, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01144, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01319, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02068, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01865, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02108, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02647, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03037, EN.Certificate.DegreeTransfer.P001.m0459)]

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (3708461) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00187, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01028, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01319, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01851, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02068, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02530, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02647, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02697, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03037, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (2493877) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00193, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00787, EN.Certificate.DegreeTransfer.P002.m0641), (EN.Certificate.SharedKeys.v01144, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01851, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02068, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01331, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02108, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02697, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03037, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (1873851) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00185, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01040, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01865, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01331, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02108, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02530, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02647, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02697, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03037, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (4857511) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01033, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03903, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04222, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05080, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05834, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05421, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06263, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06037, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06368, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08623, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08894, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (3759019) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01028, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03955, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04222, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05178, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05834, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05974, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06263, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08544, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05471, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06368, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08325, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08894, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09607, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-693005) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01024, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04713, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05080, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05178, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05834, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07031, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08544, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07050, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08623, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08325, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08894, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (26664257) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01021, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04943, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05421, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05974, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06263, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07031, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08544, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09496, EN.Certificate.DegreeTransfer.P002.m0643), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09607, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (639645) 33554432, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01019, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04961, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06037, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05471, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06368, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07050, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08623, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08325, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08894, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09496, EN.Certificate.DegreeTransfer.P002.m0643), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09607, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09988, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10185, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (3199839) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00053, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00191, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00339, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00493, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00614, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (3199839) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00053, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00191, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00339, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00493, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00614, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-9664979) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -2), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00060, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00147, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00339, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00339, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00614, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-846751) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00182, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01046, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01870, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01340, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02110, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02527, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02642, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02702, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-88911) 4194304, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00191, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00790, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01142, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01849, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02066, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01340, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02110, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02702, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (2153603) 16777216, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00201, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00768, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01142, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01310, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02066, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01870, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02110, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02642, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (2239817) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00185, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01019, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01310, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01849, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02066, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02527, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02642, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02702, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03035, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (1896795) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01046, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v03910, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04229, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05087, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05841, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05442, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05987, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09720, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (1896795) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01046, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v03910, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04229, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05087, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05841, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05442, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05987, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09720, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-251973) 2097152, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01043, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v04701, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05087, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05087, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05841, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07017, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07017, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09765, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1976301) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01040, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v04961, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05442, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05987, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07017, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09496, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09720, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09765, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-1976301) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01040, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v04961, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05442, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05987, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07017, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08747, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09496, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09720, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09765, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10192, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-44796961) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00252, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01067, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01923, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01398, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02184, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02546, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02752, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02757, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03077, EN.Certificate.DegreeTransfer.P001.m0459)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-6863863) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00257, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00845, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01260, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01918, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02182, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01398, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02184, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02757, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03077, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-18139481) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00259, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00842, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01260, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01389, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02182, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01923, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02184, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02752, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03077, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (6749019) 33554432, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00254, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01055, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01389, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01918, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02182, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02546, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02752, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02757, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03077, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1379331) 8388608, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01067, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03916, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04238, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05094, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05850, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05428, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06277, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08267, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08754, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06012, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06319, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08582, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08789, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09725, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10002, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-2593521) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01062, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03935, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04238, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05150, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05850, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05980, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06277, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08563, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08754, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05459, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06319, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08789, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09593, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09725, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10016, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-3484085) 33554432, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01058, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04720, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05094, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05150, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05850, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07024, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08267, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08563, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08754, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07064, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08582, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08789, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09774, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10002, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10016, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-10635567) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01055, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04950, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05428, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05980, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06277, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07024, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08267, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08563, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08754, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09504, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09593, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09725, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09774, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10002, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10016, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (20998053) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01053, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04979, EN.Certificate.DegreeTransfer.P001.m0639), (EN.Certificate.SharedKeys.v06012, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05459, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06319, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07064, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08582, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08789, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09504, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09560, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09593, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09725, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09774, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v10002, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10016, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10197, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00027, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00017, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-144333) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00114, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00270, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00402, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-14699699) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00014, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00225, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00402, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00471, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (1608243) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00162, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00270, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00471, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (854729) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00238, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00808, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01241, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01379, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02152, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01955, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02240, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-4953831) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00222, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01083, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01379, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01904, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02152, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02521, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02773, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-6913747) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00228, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00861, EN.Certificate.DegreeTransfer.P002.m0641), (EN.Certificate.SharedKeys.v01241, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01904, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02152, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01410, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02240, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02773, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (337403) 4194304, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00220, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01000, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01955, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01410, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02240, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02521, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02773, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03058, EN.Certificate.DegreeTransfer.P001.m0459)]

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1234109) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01088, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03922, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04245, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05143, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05864, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05449, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08274, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06024, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08643, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (4206601) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01083, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03961, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04245, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05192, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05864, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05999, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08570, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05466, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08332, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1835803) 8388608, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01079, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04739, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05143, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05192, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05864, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07091, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08274, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08570, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07071, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08643, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08332, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09792, EN.Certificate.DegreeTransfer.P002.m0647), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-5458327) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01076, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04968, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05449, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v05999, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07091, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08274, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08570, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09492, EN.Certificate.DegreeTransfer.P002.m0648), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09792, EN.Certificate.DegreeTransfer.P002.m0647), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (137461) 4194304, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01074, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04936, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06024, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05466, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07071, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08643, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08332, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08901, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09492, EN.Certificate.DegreeTransfer.P002.m0648), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09792, EN.Certificate.DegreeTransfer.P002.m0647), (EN.Certificate.SharedKeys.v10009, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10204, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (48579493) 67108864, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01101, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v03942, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04251, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05157, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05870, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05454, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08291, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06005, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08589, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (48579493) 67108864, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01101, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v03942, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04251, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05157, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05870, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05454, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08291, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06005, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08589, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-28040161) 33554432, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01098, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v04746, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05157, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05157, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05870, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07084, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08291, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08589, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07084, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08589, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08291, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09796, EN.Certificate.DegreeTransfer.P002.m0647), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (63094053) 67108864, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01095, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v04954, EN.Certificate.DegreeTransfer.P002.m0649), (EN.Certificate.SharedKeys.v05454, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06005, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07084, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08291, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08589, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09501, EN.Certificate.DegreeTransfer.P002.m0650), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09796, EN.Certificate.DegreeTransfer.P002.m0647), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (63094053) 67108864, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01095, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v04954, EN.Certificate.DegreeTransfer.P002.m0649), (EN.Certificate.SharedKeys.v05454, EN.Certificate.DegreeTransfer.P002.m0646), (EN.Certificate.SharedKeys.v06005, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07084, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08291, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08589, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09501, EN.Certificate.DegreeTransfer.P002.m0650), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09739, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09796, EN.Certificate.DegreeTransfer.P002.m0647), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10211, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-3100753) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00087, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00295, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00537, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00690, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-3100753) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00087, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00295, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00537, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00690, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2672775) 33554432, #[(⟨3, 7, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -2), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00085, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00456, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00690, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-13933) 16777216, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00285, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01114, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01453, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02038, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02283, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1771389) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00295, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00883, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01453, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02283, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02427, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (1055257) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00282, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01168, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02038, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02283, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (1761653) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00280, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01960, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02427, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03341, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-287775) 33554432, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01114, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v03967, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04255, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05213, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05884, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-287775) 33554432, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01114, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v03967, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04255, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05213, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05884, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (388665) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01111, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04904, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05213, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05213, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05884, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-2645) 8388608, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01108, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v05066, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09508, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2645) 8388608, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01108, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v05066, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08908, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09508, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10872, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-5580175) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00107, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00320, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00563, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00566, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00709, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1055513) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00102, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00389, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00566, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00647, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00709, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-3247937) 33554432, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00104, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00376, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00563, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00647, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00709, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00432
end
