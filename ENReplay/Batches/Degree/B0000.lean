module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0441

noncomputable def maskMove1 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0442

noncomputable def maskMove2 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0443

noncomputable def maskMove3 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0469

noncomputable def maskMove4 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0470

noncomputable def maskMove5 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0448

noncomputable def maskMove6 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0445

noncomputable def maskMove7 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0449

noncomputable def maskMove8 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0447

noncomputable def maskMove9 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0444

noncomputable def maskMove10 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0582

noncomputable def maskMove11 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0450

noncomputable def maskMove12 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0599

noncomputable def maskMove13 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0446

noncomputable def maskMove14 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0603

noncomputable def maskMove15 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0481

noncomputable def maskMove16 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0478

noncomputable def maskMove17 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0482

noncomputable def maskMove18 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0480

noncomputable def maskMove19 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0483

noncomputable def maskMove20 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0479

noncomputable def maskMove21 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0569

noncomputable def maskMove22 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0477

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00000 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9154084137073987092537939737355583) 10222334440240441893669414648152064, #[(⟨2, 1, 0, 0, #[0, 0]⟩, 1), (⟨2, 1, 0, 0, #[0, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00001, maskMove0), (EN.Certificate.SharedKeys.v00012, maskMove1), (EN.Certificate.SharedKeys.v00069, maskMove2)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-60095881) 67108864, #[(⟨2, 1, 0, 0, #[0, 0]⟩, 1), (⟨2, 1, 0, 0, #[0, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, maskMove3), (EN.Certificate.SharedKeys.v00027, maskMove4), (EN.Certificate.SharedKeys.v00074, maskMove2)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, maskMove3), (EN.Certificate.SharedKeys.v00017, maskMove1), (EN.Certificate.SharedKeys.v00074, maskMove2)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00012 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-57490125120644918292064737059969629) 168668518263967291245545341694509056, #[(⟨3, 3, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00027, maskMove1), (EN.Certificate.SharedKeys.v00113, maskMove5), (EN.Certificate.SharedKeys.v00269, maskMove6), (EN.Certificate.SharedKeys.v00398, maskMove7), (EN.Certificate.SharedKeys.v00575, maskMove8)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00012 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-122800037088270267021389513043277) 567907468902246771870523036008448, #[(⟨3, 3, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00017, maskMove1), (EN.Certificate.SharedKeys.v00161, maskMove9), (EN.Certificate.SharedKeys.v00269, maskMove6), (EN.Certificate.SharedKeys.v00470, maskMove10), (EN.Certificate.SharedKeys.v00575, maskMove8)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00012 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-11405594728686237534374981446971445) 21083564782995911405693167711813632, #[(⟨3, 3, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00013, maskMove1), (EN.Certificate.SharedKeys.v00215, maskMove11), (EN.Certificate.SharedKeys.v00398, maskMove7), (EN.Certificate.SharedKeys.v00470, maskMove10), (EN.Certificate.SharedKeys.v00575, maskMove8)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00047 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-951429) 33554432, #[(⟨3, 3, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00056, maskMove1), (EN.Certificate.SharedKeys.v00137, maskMove5), (EN.Certificate.SharedKeys.v00328, maskMove6), (EN.Certificate.SharedKeys.v00328, maskMove7), (EN.Certificate.SharedKeys.v00610, maskMove8)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00047 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (44497382034469532177814947877025) 1277791805030055236708676831019008, #[(⟨3, 3, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00048, maskMove12), (EN.Certificate.SharedKeys.v00180, maskMove9), (EN.Certificate.SharedKeys.v00328, maskMove6), (EN.Certificate.SharedKeys.v00489, maskMove13), (EN.Certificate.SharedKeys.v00610, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (2336977) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00069 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1956691) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00074, maskMove14), (EN.Certificate.SharedKeys.v00269, maskMove15), (EN.Certificate.SharedKeys.v00524, maskMove16), (EN.Certificate.SharedKeys.v00575, maskMove17), (EN.Certificate.SharedKeys.v00677, maskMove18)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1956691) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00069 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-12268175) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00070, maskMove2), (EN.Certificate.SharedKeys.v00446, maskMove19), (EN.Certificate.SharedKeys.v00575, maskMove17), (EN.Certificate.SharedKeys.v00575, maskMove20), (EN.Certificate.SharedKeys.v00677, maskMove18)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00091 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-15620521) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00100, maskMove2), (EN.Certificate.SharedKeys.v00304, maskMove15), (EN.Certificate.SharedKeys.v00540, maskMove16), (EN.Certificate.SharedKeys.v00540, maskMove17), (EN.Certificate.SharedKeys.v00693, maskMove18)]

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

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00091 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-10294419) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00092, maskMove21), (EN.Certificate.SharedKeys.v00363, maskMove22), (EN.Certificate.SharedKeys.v00540, maskMove16), (EN.Certificate.SharedKeys.v00634, maskMove20), (EN.Certificate.SharedKeys.v00693, maskMove18)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-10294419) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows00000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0469

noncomputable def maskMove1 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0470

noncomputable def maskMove2 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0443

noncomputable def maskMove3 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0442

noncomputable def maskMove4 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0448

noncomputable def maskMove5 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0445

noncomputable def maskMove6 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0449

noncomputable def maskMove7 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0447

noncomputable def maskMove8 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0583

noncomputable def maskMove9 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0582

noncomputable def maskMove10 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0450

noncomputable def maskMove11 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P003.m1205

noncomputable def maskMove12 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0585

noncomputable def maskMove13 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0586

noncomputable def maskMove14 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0587

noncomputable def maskMove15 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P003.m1206

noncomputable def maskMove16 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0589

noncomputable def maskMove17 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0590

noncomputable def maskMove18 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0591

noncomputable def maskMove19 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0596

noncomputable def maskMove20 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0597

noncomputable def maskMove21 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0593

noncomputable def maskMove22 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0595

noncomputable def maskMove23 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0471

noncomputable def maskMove24 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0598

noncomputable def maskMove25 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0594

noncomputable def maskMove26 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0599

noncomputable def maskMove27 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0444

noncomputable def maskMove28 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0446

noncomputable def maskMove29 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0600

noncomputable def maskMove30 : CheckedMaskMove := EN.Certificate.DegreeTransfer.P001.m0592

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1387853) 8388608, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[0, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00003, maskMove0), (EN.Certificate.SharedKeys.v00037, maskMove1), (EN.Certificate.SharedKeys.v00078, maskMove2)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3070777) 33554432, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, maskMove0), (EN.Certificate.SharedKeys.v00021, maskMove3), (EN.Certificate.SharedKeys.v00078, maskMove2)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2216971) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00037, maskMove3), (EN.Certificate.SharedKeys.v00126, maskMove4), (EN.Certificate.SharedKeys.v00289, maskMove5), (EN.Certificate.SharedKeys.v00411, maskMove6), (EN.Certificate.SharedKeys.v00595, maskMove7)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2741103) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00031, maskMove3), (EN.Certificate.SharedKeys.v00167, maskMove8), (EN.Certificate.SharedKeys.v00289, maskMove5), (EN.Certificate.SharedKeys.v00474, maskMove9), (EN.Certificate.SharedKeys.v00595, maskMove7)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6878987) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, maskMove3), (EN.Certificate.SharedKeys.v00235, maskMove10), (EN.Certificate.SharedKeys.v00411, maskMove6), (EN.Certificate.SharedKeys.v00474, maskMove9), (EN.Certificate.SharedKeys.v00595, maskMove7)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00113 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-91824360521548236875507092883453153) 337337036527934582491090683389018112, #[(⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00126, maskMove4), (EN.Certificate.SharedKeys.v00726, maskMove11), (EN.Certificate.SharedKeys.v00876, maskMove12), (EN.Certificate.SharedKeys.v00941, maskMove13), (EN.Certificate.SharedKeys.v01520, maskMove14), (EN.Certificate.SharedKeys.v00941, maskMove15), (EN.Certificate.SharedKeys.v01520, maskMove16), (EN.Certificate.SharedKeys.v01620, maskMove17), (EN.Certificate.SharedKeys.v01775, maskMove18)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00113 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-36945531655725940345206970319247) 162259276829213363391578010288128, #[(⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00119, maskMove4), (EN.Certificate.SharedKeys.v00749, maskMove19), (EN.Certificate.SharedKeys.v00876, maskMove12), (EN.Certificate.SharedKeys.v01272, maskMove20), (EN.Certificate.SharedKeys.v01520, maskMove14), (EN.Certificate.SharedKeys.v01272, maskMove21), (EN.Certificate.SharedKeys.v01520, maskMove16), (EN.Certificate.SharedKeys.v01694, maskMove22), (EN.Certificate.SharedKeys.v01775, maskMove18)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00113 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6032701) 33554432, #[(⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00114, maskMove23), (EN.Certificate.SharedKeys.v00802, maskMove24), (EN.Certificate.SharedKeys.v00941, maskMove13), (EN.Certificate.SharedKeys.v01272, maskMove20), (EN.Certificate.SharedKeys.v01520, maskMove14), (EN.Certificate.SharedKeys.v01372, maskMove25), (EN.Certificate.SharedKeys.v01620, maskMove17), (EN.Certificate.SharedKeys.v01694, maskMove22), (EN.Certificate.SharedKeys.v01775, maskMove18)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-6032701) 33554432, #[(⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-11997061) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00062, maskMove3), (EN.Certificate.SharedKeys.v00150, maskMove4), (EN.Certificate.SharedKeys.v00348, maskMove5), (EN.Certificate.SharedKeys.v00348, maskMove6), (EN.Certificate.SharedKeys.v00623, maskMove7)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, maskMove26), (EN.Certificate.SharedKeys.v00200, maskMove27), (EN.Certificate.SharedKeys.v00348, maskMove5), (EN.Certificate.SharedKeys.v00502, maskMove28), (EN.Certificate.SharedKeys.v00623, maskMove7)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00137 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (186843070472210966705401013445407995) 769798574096995499270493975309451264, #[(⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00150, maskMove4), (EN.Certificate.SharedKeys.v00737, maskMove11), (EN.Certificate.SharedKeys.v00904, maskMove12), (EN.Certificate.SharedKeys.v00904, maskMove13), (EN.Certificate.SharedKeys.v01541, maskMove14), (EN.Certificate.SharedKeys.v00957, maskMove15), (EN.Certificate.SharedKeys.v01557, maskMove16), (EN.Certificate.SharedKeys.v01557, maskMove17), (EN.Certificate.SharedKeys.v01791, maskMove18)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00137 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1710793) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00141, maskMove29), (EN.Certificate.SharedKeys.v00765, maskMove19), (EN.Certificate.SharedKeys.v00904, maskMove12), (EN.Certificate.SharedKeys.v01293, maskMove20), (EN.Certificate.SharedKeys.v01541, maskMove14), (EN.Certificate.SharedKeys.v01309, maskMove21), (EN.Certificate.SharedKeys.v01557, maskMove16), (EN.Certificate.SharedKeys.v01710, maskMove22), (EN.Certificate.SharedKeys.v01791, maskMove18)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (1710793) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00137 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1941915070075583317914469526507004269) 3464093583436479746717222888892530688, #[(⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00138, maskMove4), (EN.Certificate.SharedKeys.v00823, maskMove30), (EN.Certificate.SharedKeys.v00957, maskMove15), (EN.Certificate.SharedKeys.v01309, maskMove21), (EN.Certificate.SharedKeys.v01557, maskMove16), (EN.Certificate.SharedKeys.v01309, maskMove25), (EN.Certificate.SharedKeys.v01557, maskMove17), (EN.Certificate.SharedKeys.v01710, maskMove22), (EN.Certificate.SharedKeys.v01791, maskMove18)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0441), (EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0441), (EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00021, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00216, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00399, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00161 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-6776993) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00749, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01107, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01272, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02028, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01832, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02028, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02620, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03021, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00161 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-6776993) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00749, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01107, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01272, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02028, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01832, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02028, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02620, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03021, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00161 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-7510563) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00162, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00997, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01272, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01832, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02028, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02513, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02620, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02620, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03021, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00161 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-7510563) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00162, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00997, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01272, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01832, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02028, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02513, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02620, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02620, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03021, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-13642501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00141, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00329, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00338, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-7297) 262144, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00049, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00190, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00338, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00490, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (205) 32768, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00052, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00181, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00329, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00490, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00180 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (400471488631053294972089618761438313) 1539597148193990998540987950618902528, #[(⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00200, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00765, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01141, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01309, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02065, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01864, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02107, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02641, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03034, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00180 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (375997736759683403193072324471431759) 1539597148193990998540987950618902528, #[(⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00190, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00786, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01141, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01848, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02065, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01330, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02107, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02696, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03034, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00180 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (661339578230363260756664314598311243) 769798574096995499270493975309451264, #[(⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00184, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01018, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01309, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01848, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02065, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02526, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02641, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02696, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03034, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00180 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (19152275) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00181, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01039, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01864, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01330, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02107, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02526, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02641, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02696, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03034, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00027, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00017, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-144333) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00114, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00270, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00402, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-14699699) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00014, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00225, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00402, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00471, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (1608243) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00162, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00270, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00471, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00215 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-896544281929384690562207258504658989) 12144133315005644969679264602004652032, #[(⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00235, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00802, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01238, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01372, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02149, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01954, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02239, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02717, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03055, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00215 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-11037711) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00225, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00860, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01238, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01901, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02149, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01409, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02239, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02772, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03055, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00215 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-19820911) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00219, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01073, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01372, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01901, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02149, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02513, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02717, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02772, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03055, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00215 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-377092368944960851479521390304812053) 1734876187857949281382752086000664576, #[(⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00216, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00997, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01954, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01409, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02239, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02513, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02717, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02772, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03055, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00250 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-25587220558642841813632473493957) 479171926886270713765753811632128, #[(⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00256, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00839, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01259, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01388, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02181, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01917, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02181, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02751, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03076, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00250 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-3583539) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00256, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00839, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01259, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01388, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02181, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01917, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02181, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02751, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03076, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00250 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-819731) 33554432, #[(⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00251, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01052, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01388, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01917, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02181, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02539, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02751, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02751, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03076, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00250 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-93649264343244033724581829222117) 3833375415090165710126030493057024, #[(⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00251, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01052, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01388, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01917, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02181, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02539, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02751, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02751, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03076, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-8362567) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00078, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00289, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00530, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00683, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-4861317) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00530, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00683, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-3084933) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00450, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00683, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00048
end
