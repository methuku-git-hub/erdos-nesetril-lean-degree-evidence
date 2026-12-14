module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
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
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (472365955617103316325981462164723) 5111167220120220946834707324076032, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01403, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04109, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04354, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05623, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06747, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05637, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06754, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07233, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07768, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09967, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09974, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P002.m0726)]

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (2325997) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01398, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04238, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04354, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06305, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06747, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06319, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06754, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09135, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07581, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07768, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10326, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P002.m0726)]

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

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (11133065) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01394, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05030, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05623, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06305, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06747, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07462, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09135, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09770, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09967, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10326, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10967, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P002.m0726)]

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-10867) 8388608, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01391, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05055, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05637, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06319, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06754, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07462, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09135, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09291, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09774, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09974, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10967, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P002.m0726)]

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01388 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (647075037450928262293620771587111) 5111167220120220946834707324076032, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01389, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07024, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07233, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07581, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07768, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09770, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09967, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10326, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10607, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09774, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09974, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10333, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10967, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11058, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11461, EN.Certificate.DegreeTransfer.P002.m0726)]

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-3682535) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00472, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01424, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02630, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v01701, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03099, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03225, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-4408493) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00475, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01282, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02555, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02626, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01701, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03099, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03225, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1049067) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00482, EN.Certificate.DegreeTransfer.P002.m0762), (EN.Certificate.SharedKeys.v01275, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v02555, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02630, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v03099, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0703)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-5251605) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00480, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01412, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v02626, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v03225, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03604, EN.Certificate.DegreeTransfer.P002.m0703)]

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

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-2669163) 16777216, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01424, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04116, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04360, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05644, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06766, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06793, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07275, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-3146703222922955428327203983252528093) 12144133315005644969679264602004652032, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01419, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04209, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04360, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06333, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06766, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06382, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06793, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1580023) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01415, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05012, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05644, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06333, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06766, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07438, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (730809) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01412, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05062, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06382, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06793, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07438, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09345, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09792, EN.Certificate.DegreeTransfer.P002.m0765), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01409 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1573005432225819312307446764960306527) 6072066657502822484839632301002326016, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01410, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07071, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07275, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09792, EN.Certificate.DegreeTransfer.P002.m0765), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11065, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11468, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-4540003) 33554432, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00499, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01441, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01717, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02706, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02706, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03237, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03620, EN.Certificate.DegreeTransfer.P002.m0703)]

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

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-13153723) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00506, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01300, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01717, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02571, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02571, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03148, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03620, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-5142437) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00496, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01333, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02571, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02706, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01727, EN.Certificate.DegreeTransfer.P002.m0767), (EN.Certificate.SharedKeys.v03148, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03237, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03620, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-5142437) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00496, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01333, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02571, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02706, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03136, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01727, EN.Certificate.DegreeTransfer.P002.m0767), (EN.Certificate.SharedKeys.v03148, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03237, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03620, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2521768715301742664206356692915475193) 6928187166872959493434445777785061376, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01441, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04122, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04366, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05658, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05658, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08472, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09352, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07281, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07848, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11071, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-3622995) 16777216, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01437, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04216, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04366, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06347, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06347, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09161, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09352, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07601, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07848, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (70314736435862629273580109146397209) 2309395722290986497811481925928353792, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01433, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05037, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05658, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06347, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07451, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08472, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09161, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09352, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10962, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11071, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (1021639) 33554432, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01433, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05037, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05658, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06347, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06779, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07451, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08472, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09161, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09352, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10962, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11071, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01430 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (2791589) 33554432, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01431, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07078, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07281, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07601, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07848, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10962, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11071, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11250, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11475, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1580591) 33554432, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00534, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01457, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01755, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-39705) 2097152, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00537, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01453, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01755, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-141481) 8388608, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00531, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02208, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-141481) 8388608, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00531, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02208, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03281, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03527, EN.Certificate.DegreeTransfer.P002.m0779), (EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03648, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1124709) 33554432, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01457, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04127, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04372, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07297, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (120717) 16777216, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01453, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04255, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04372, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07627, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (25287) 33554432, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01449, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05262, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (25287) 33554432, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01449, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05262, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06811, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09178, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09358, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P002.m0797)]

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

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01446 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-2835059) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01447, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07097, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07297, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07627, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11301, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11481, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11636, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1272653) 33554432, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00570, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01477, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01770, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02815, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03318, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03557, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-350537) 8388608, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00566, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01509, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01770, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02892, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03318, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2257261) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00563, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02096, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02815, EN.Certificate.DegreeTransfer.P002.m0777), (EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03301, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03203, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03557, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-4796641) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00561, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02228, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02892, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03318, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03203, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03557, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03571, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03680, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-6333107) 33554432, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01477, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04132, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04377, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05693, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06824, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08489, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07308, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1282001) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01472, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04259, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04377, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06417, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06824, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07637, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-6452775) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01468, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05220, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05693, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06817, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08350, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08489, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09806, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1393289) 16777216, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01465, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05269, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06417, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06824, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08350, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08489, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09184, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09369, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01462 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-6371787) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01463, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07109, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07308, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07637, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09806, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10738, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10432, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11082, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11487, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11642, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1231077) 33554432, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01494, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04138, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04383, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08494, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07302, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07879, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P002.m0797)]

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

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-337801) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01490, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04266, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04383, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09191, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07631, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07879, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P002.m0797)]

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

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-524919) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01486, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05276, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08398, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08494, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09191, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11089, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P002.m0797)]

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

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-524919) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01486, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05276, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06830, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08398, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08494, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09191, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09376, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11089, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01483 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (121381) 8388608, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01484, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07103, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07302, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07631, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07879, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10070, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10425, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11089, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11314, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11494, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11649, EN.Certificate.DegreeTransfer.P002.m0797)]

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

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-2374691) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00556, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01514, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01766, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02876, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03296, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02897, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03314, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P002.m0775)]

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

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-452873) 16777216, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00566, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01472, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01766, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02810, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03296, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02850, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03314, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-2786615) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00553, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02092, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02810, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02876, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03296, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03200, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1923447) 33554432, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00551, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02224, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02850, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02897, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03314, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03200, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03551, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03576, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03675, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-362501) 33554432, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01514, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04144, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04388, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05719, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06836, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06843, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07314, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (581241) 16777216, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01509, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04259, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04388, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06431, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06836, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06445, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06843, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07637, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (1375939) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01505, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05283, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05719, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06431, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06836, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P002.m0797)]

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (1094193) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01502, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05297, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06445, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06843, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08500, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09203, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09388, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01499 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-872617) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01500, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07116, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07314, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07637, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10766, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10091, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10773, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11333, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11518, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11673, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-3054623) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00605, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1475069) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00601, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01667, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03025, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03065, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1248037) 33554432, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02038, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03025, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-395851) 16777216, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00596, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02249, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03065, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03531, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03713, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (130549) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04150, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04394, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10112, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10794, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (1196371) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01530, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04272, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04394, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06459, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06508, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07678, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10794, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1333219) 33554432, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05213, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06459, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10112, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10794, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-3330687) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01523, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05304, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06508, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08478, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09402, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01520 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-4905355) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01521, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07155, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07678, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10112, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10794, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10138, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10825, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00624
end
