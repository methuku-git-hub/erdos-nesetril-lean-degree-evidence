module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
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
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-410227) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00379, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01135, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01509, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02096, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02334, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02892, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03203, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-792597) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00389, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00932, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01509, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01584, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02334, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02468, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02892, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (586423) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00376, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01208, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01584, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02096, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02334, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02739, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03203, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-101525) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00374, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01997, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02468, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02892, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02739, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03003, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03203, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03449, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (3903511) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00320, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00896, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01468, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01472, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02298, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02450, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02841, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02850, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (100311) 2097152, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00311, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01130, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01472, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02055, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02298, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02596, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02850, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (116369) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00314, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01126, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01468, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02055, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02298, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02587, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02841, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-5368535) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00309, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01978, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02450, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02587, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02841, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02596, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02850, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03113, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03359, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-3340791) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01135, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03973, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04259, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05220, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05888, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06417, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08350, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06094, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06445, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08684, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-4364929) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01130, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03986, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04259, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05241, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05888, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06075, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06417, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06445, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-360075) 4194304, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01126, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04909, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05220, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05241, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05888, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08234, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08350, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08684, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (1481135) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01123, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05073, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06075, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06417, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08234, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08350, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08663, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08921, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-28585) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01121, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05101, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06094, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06445, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08684, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08364, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08942, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09631, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09645, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10642, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10877, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-562823) 33554432, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00354, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00914, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01490, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01563, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02315, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02440, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02829, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-2256907) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00344, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01151, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01490, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02075, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02315, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02575, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02829, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-2770503) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00341, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01189, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01563, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02075, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02315, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02642, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (2189601) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00339, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01870, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02440, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02575, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02829, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02642, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03132, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03378, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-178329) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01156, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03979, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04266, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05234, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05895, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05511, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06087, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06438, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (1479089) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01151, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03992, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04266, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05248, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05895, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06081, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05518, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06438, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2697807) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01147, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04914, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05234, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05248, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05895, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (1736383) 16777216, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01144, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05080, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05511, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06081, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06424, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08357, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08928, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (2412501) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01142, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05087, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06087, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05518, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06438, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08371, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08949, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10884, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-447331) 16777216, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00079, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00292, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00531, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00601, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1270765) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00076, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00462, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00588, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00601, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-2633757) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00085, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00282, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00531, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00588, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00684, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-850171) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00453, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01177, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01667, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02208, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02732, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03065, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-405629) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00462, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00989, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01663, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01667, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02494, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03065, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-473491) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00456, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01168, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01663, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02208, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02394, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-3059563) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00451, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02015, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02494, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02732, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03065, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03265, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03511, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-441875) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00292, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00880, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01449, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01530, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02421, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02930, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-880619) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00276, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01172, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01530, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02034, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02930, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03092, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (297797) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00282, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01111, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01449, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02034, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02279, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02553, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03092, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (301697) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00274, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01957, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02421, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02553, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02930, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03092, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03338, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-2715135) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01177, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03998, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04272, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05262, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06508, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06189, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06634, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1467471) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01172, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04050, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04272, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05367, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06106, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06508, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06634, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08438, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-641753) 33554432, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01168, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04904, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05262, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05367, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05905, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08296, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08438, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-76527) 16777216, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01165, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05108, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06106, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06508, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08392, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08970, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1355273) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01163, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05206, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06189, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06634, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08296, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08438, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09048, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10247, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10705, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10891, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-1309631) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00351, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00910, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01486, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01567, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02311, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02437, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02820, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02949, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03375, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-4125309) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00335, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01193, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01567, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02071, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02311, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02651, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02949, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03129, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03375, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-778217) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00341, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01147, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01486, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02071, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02311, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02566, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02820, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03129, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03375, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-150943) 4194304, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00333, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01867, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02437, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02566, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02820, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02651, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02949, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03129, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03375, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-525289) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01198, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04004, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04285, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05276, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05918, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05588, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06515, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08398, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08976, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06175, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06620, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08845, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09055, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09673, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10254, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-3881983) 33554432, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01193, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04056, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04285, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05374, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05918, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06112, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06515, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08976, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05651, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06620, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08445, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09055, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10254, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-478401) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01189, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04914, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05276, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05374, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05918, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08398, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08976, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08301, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08845, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08445, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09055, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-11884121) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01186, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05115, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05588, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06112, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06515, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08239, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08398, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08719, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08976, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09673, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10254, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (2327333) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01184, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05185, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06175, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05651, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06620, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08301, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08845, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08445, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09055, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09673, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10254, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10380, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10712, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10898, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-153277) 33554432, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00097, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00386, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00553, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00654, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00703, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-153277) 33554432, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00097, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00386, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00553, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00654, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00703, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-588451) 2097152, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -2), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00104, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00314, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00553, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00553, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00703, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-730105) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00370, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01211, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01588, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02092, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02330, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02745, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03006, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03200, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-68123) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00386, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00929, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01505, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01588, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02330, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02462, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02883, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03006, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (38159) 524288, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00376, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01126, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01505, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02092, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02330, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02587, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02883, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03200, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2288943) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00368, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01994, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02462, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02587, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02883, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02745, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03006, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03200, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03446, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (628961) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01211, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04011, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04292, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05283, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05925, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06125, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10271, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (628961) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01211, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04011, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04292, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05283, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05925, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06125, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10271, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-2894925) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01208, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04909, EN.Certificate.DegreeTransfer.P002.m0690), (EN.Certificate.SharedKeys.v05283, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05283, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05925, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10387, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-338641) 16777216, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01205, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v05136, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06125, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09581, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P002.m0692), (EN.Certificate.SharedKeys.v10271, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10387, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-338641) 16777216, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01205, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v05136, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06125, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06536, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08246, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08404, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08733, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08988, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09581, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P002.m0692), (EN.Certificate.SharedKeys.v10271, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10387, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10670, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10905, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-17645233) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00429, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01232, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01646, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02171, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02378, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02685, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02989, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03249, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03495, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (3361291) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00438, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00975, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01642, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01646, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02378, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02480, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02980, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02989, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03495, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-19547125) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00432, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01223, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01642, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02171, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02378, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02676, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02980, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03249, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03495, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (2338553) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00427, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01888, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02480, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02676, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02980, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02685, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02989, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03249, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03495, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-8421231) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01232, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04017, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04301, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05290, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05934, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05595, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06529, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08411, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08995, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06150, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06571, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08775, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09014, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09692, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10264, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10677, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10910, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00496
end
