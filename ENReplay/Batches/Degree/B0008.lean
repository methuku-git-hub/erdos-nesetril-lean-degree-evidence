module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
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
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-7624901) 33554432, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01227, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04036, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04301, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05346, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05934, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06118, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06529, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08740, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08995, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05630, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06571, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08424, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10264, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10691, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-2620583) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01223, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04921, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05290, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05346, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05934, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08260, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08411, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08740, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08995, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08279, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08424, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10392, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10691, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-4513751) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01220, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05122, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05595, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06118, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06529, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08260, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08411, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08740, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08995, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09553, EN.Certificate.DegreeTransfer.P002.m0694), (EN.Certificate.SharedKeys.v09692, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10264, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10392, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10691, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (545293) 16777216, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01218, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05164, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06150, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05630, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06571, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08279, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08424, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09553, EN.Certificate.DegreeTransfer.P002.m0694), (EN.Certificate.SharedKeys.v09692, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09685, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10264, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10392, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10691, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-953471) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00414, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00947, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01627, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02364, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02423, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02934, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-3632357) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00405, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01248, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01627, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02364, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02630, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02934, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (603045) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00408, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01244, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01623, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02364, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02621, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-298299) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00403, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01835, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02423, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02621, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02630, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02934, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03221, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03467, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-4927023) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01253, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04023, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04308, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05339, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05948, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06162, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06613, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1540237) 33554432, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01248, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04062, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04308, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05948, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06137, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05644, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06613, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (2220161) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01244, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04926, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05339, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05948, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08274, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08313, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (113589) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01241, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05143, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06137, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06550, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08274, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09002, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (1243769) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01239, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05171, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06162, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05644, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06613, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08313, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08465, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09075, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10917, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-8399949) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01266, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04043, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04314, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05954, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05623, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06143, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10259, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-8399949) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01266, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04043, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04314, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05954, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05623, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06143, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10259, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-20189267) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01263, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04931, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05954, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10406, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (1000941) 16777216, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01260, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v05150, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05623, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06143, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09548, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10259, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10406, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (1000941) 16777216, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01260, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v05150, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05623, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06143, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06564, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08284, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08431, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09021, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09548, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10259, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10406, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10924, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-6527921) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00477, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01287, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01705, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1688985) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00475, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01419, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v01705, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (1049661) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00486, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01278, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01698, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-10588305) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00482, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01415, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01698, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03095, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03606, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-5613537) 33554432, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01287, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04068, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04318, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07246, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (155009) 16777216, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01282, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04209, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04318, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10276, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1912269) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01278, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04990, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07407, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09744, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10276, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (4265147) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01275, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05012, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07407, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08337, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09217, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-3767097) 33554432, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01273, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07037, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07246, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07594, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09744, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09855, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10276, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10474, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10530, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-6449983) 67108864, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00509, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01304, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01721, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03153, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0703)]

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

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4908375) 67108864, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00506, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01437, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01721, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02699, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02699, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03235, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1322873) 33554432, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00503, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01336, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02699, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01730, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03153, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03235, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-1322873) 33554432, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00503, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01336, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02699, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01730, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03153, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03235, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03623, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-26245406285614234431907495576711697) 192449643524248874817623493827362816, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01304, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04074, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04324, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08344, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07252, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-66561786383058122592785012661778811) 1732046791718239873358611444446265344, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01300, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04216, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04324, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06214, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06214, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09094, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07601, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-752461) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01296, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v04994, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06214, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07420, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08344, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09094, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0726)]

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

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-752461) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01296, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v04994, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06214, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07420, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08344, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09094, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09224, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0726)]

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-151321556629834929300664118651105183) 1539597148193990998540987950618902528, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01294, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07044, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07252, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07601, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09862, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10481, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (1339837) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01324, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04079, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04330, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05511, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07226, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (1141971) 16777216, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01319, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04222, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04330, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06221, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06263, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09099, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07570, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10314, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (7424491) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01315, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05001, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05511, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06221, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07432, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09099, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (516741) 8388608, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01312, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05019, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06263, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07432, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09099, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09230, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09765, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10314, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-4461297) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01310, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07017, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07226, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07570, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09869, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10488, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09765, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10314, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-7896423) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00491, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01345, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02575, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02711, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v01733, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03241, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-605651) 16777216, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00493, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01340, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02568, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02702, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01733, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03241, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-815347) 16777216, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00503, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01296, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02568, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02575, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03157, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0703)]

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

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4042115) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00496, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01433, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02702, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02711, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03241, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03617, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-2770387) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01345, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04086, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04336, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05518, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05574, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06729, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07257, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-21330053973935240455528782616161701) 866023395859119936679305722223132672, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01340, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04229, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04336, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06228, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06729, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07607, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (1522369) 33554432, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01336, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04994, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05518, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06228, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06682, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07413, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (5168221) 33554432, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01333, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05037, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05574, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06729, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07413, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09258, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (2414249) 8388608, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01331, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07050, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07257, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07607, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09747, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09890, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10516, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09785, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11033, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11441, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-27478303) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00515, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01366, EN.Certificate.DegreeTransfer.P002.m0752), (EN.Certificate.SharedKeys.v02669, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02614, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03182, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v01745, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03186, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03191, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2279469) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00517, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01361, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02610, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02665, EN.Certificate.DegreeTransfer.P002.m0755), (EN.Certificate.SharedKeys.v03177, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01745, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03186, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03191, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-19209719) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00519, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01357, EN.Certificate.DegreeTransfer.P002.m0756), (EN.Certificate.SharedKeys.v01741, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02665, EN.Certificate.DegreeTransfer.P002.m0755), (EN.Certificate.SharedKeys.v03177, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02614, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03182, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v03191, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-5934067) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00521, EN.Certificate.DegreeTransfer.P002.m0757), (EN.Certificate.SharedKeys.v01354, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01741, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02610, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03177, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02669, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03182, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v03186, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03633, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-31388244663127079877973551522031) 141976867225561692967630759002112, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01366, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04092, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04342, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05532, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06696, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05560, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06722, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08385, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07263, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10523, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10565, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11040, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-18174651) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01361, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04234, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04342, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06242, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06696, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06270, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06722, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09118, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07612, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10523, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10565, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11223, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (23609287) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01357, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05008, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05532, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06242, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06696, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07425, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08385, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09118, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09754, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10523, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11040, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11223, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1455289) 8388608, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01354, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05026, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05560, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06270, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06722, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07425, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08385, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09118, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09265, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09781, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10565, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11040, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11223, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (43128243800319898283331415186033) 141976867225561692967630759002112, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01352, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07057, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07263, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07612, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09754, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09897, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10523, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09781, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10340, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10565, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11040, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11223, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11448, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-167871) 16777216, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01383, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04098, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04349, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07215, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4767475) 16777216, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01379, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04245, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04349, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09125, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07564, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1459520044524587225600724263348537081) 12144133315005644969679264602004652032, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01375, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05044, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07469, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09125, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-8065355) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01375, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05044, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07469, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08418, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09125, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09272, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-2285477) 8388608, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01373, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07011, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07215, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07564, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00560
end
