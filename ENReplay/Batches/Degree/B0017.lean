module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P012
public import ENReplay.Keys.P017
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (32417) 8388608, degreeTerms% "02620 1;02623 -1;06207 -1;09612 -1;07822 -1;10621 -1;12545 -1;12874 -1;12960 -1;13722 -1;10276 -1;13458 -1;11196 -1;13965 -1;14678 -1;14826 -1;14858 -1;15069 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02623 P000.0000;06207 P000.0001;09612 P000.0002;07822 P000.0003;10621 P000.0004;12545 P000.0005;12874 P000.0006;12960 P000.0007;13722 P000.0008;10276 P000.0009;13458 P000.0010;11196 P000.0011;13965 P000.0012;14678 P000.0013;14826 P000.0014;14858 P000.0015;15069 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3422569) 67108864, degreeTerms% "02620 1;02621 -1;08313 -1;09904 -1;10030 -1;13105 -1;10399 -1;11170 -1;13566 -1;13933 -1;10276 -1;13458 -1;11196 -1;13965 -1;14678 -1;14826 -1;14858 -1;15069 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02621 P000.0000;08313 P000.0017;09904 P000.0018;10030 P000.0019;13105 P000.0020;10399 P000.0021;11170 P000.0022;13566 P000.0023;13933 P000.0024;10276 P000.0009;13458 P000.0010;11196 P000.0011;13965 P000.0012;14678 P000.0013;14826 P000.0014;14858 P000.0015;15069 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (7366495) 67108864, degreeTerms% "02641 1;02656 -1;05546 -1;07654 -1;07755 -1;10537 -1;09624 -1;10635 -1;12887 -1;13729 -1;09813 -1;13068 -1;11089 -1;13901 -1;13498 -1;13992 -1;14787 -1;15076 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02656 P000.0000;05546 P000.0025;07654 P000.0026;07755 P000.0027;10537 P000.0028;09624 P000.0002;10635 P000.0004;12887 P000.0006;13729 P000.0008;09813 P000.0018;13068 P000.0020;11089 P000.0022;13901 P000.0024;13498 P000.0010;13992 P000.0012;14787 P000.0014;15076 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-956821) 67108864, degreeTerms% "02641 1;02651 -1;05651 -1;07654 -1;09713 -1;10537 -1;07835 -1;10635 -1;12966 -1;13729 -1;09995 -1;13068 -1;13526 -1;13901 -1;11216 -1;13992 -1;14862 -1;15076 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02651 P000.0000;05651 P000.0029;07654 P000.0026;09713 P000.0030;10537 P000.0028;07835 P000.0003;10635 P000.0004;12966 P000.0007;13729 P000.0008;09995 P000.0019;13068 P000.0020;13526 P000.0023;13901 P000.0024;11216 P000.0011;13992 P000.0012;14862 P000.0031;15076 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1281471) 16777216, degreeTerms% "02641 1;02647 -1;06368 -1;07755 -1;09713 -1;10537 -1;12549 -1;12887 -1;12966 -1;13729 -1;10366 -1;11089 -1;13526 -1;13901 -1;14659 -1;14787 -1;14862 -1;15076 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02647 P000.0000;06368 P000.0032;07755 P000.0027;09713 P000.0030;10537 P000.0028;12549 P000.0005;12887 P000.0006;12966 P000.0007;13729 P000.0008;10366 P000.0021;11089 P000.0022;13526 P000.0023;13901 P000.0024;14659 P000.0033;14787 P000.0014;14862 P000.0031;15076 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-282455) 67108864, degreeTerms% "02641 1;02644 -1;06249 -1;09624 -1;07835 -1;10635 -1;12549 -1;12887 -1;12966 -1;13729 -1;10293 -1;13498 -1;11216 -1;13992 -1;14659 -1;14787 -1;14862 -1;15076 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02644 P000.0000;06249 P000.0001;09624 P000.0002;07835 P000.0003;10635 P000.0004;12549 P000.0005;12887 P000.0006;12966 P000.0007;13729 P000.0008;10293 P000.0034;13498 P000.0010;11216 P000.0011;13992 P000.0012;14659 P000.0033;14787 P000.0014;14862 P000.0031;15076 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1087189) 16777216, degreeTerms% "02641 1;02642 -1;08253 -1;09813 -1;09995 -1;13068 -1;10366 -1;11089 -1;13526 -1;13901 -1;10293 -1;13498 -1;11216 -1;13992 -1;14659 -1;14787 -1;14862 -1;15076 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02642 P000.0000;08253 P000.0017;09813 P000.0018;09995 P000.0019;13068 P000.0020;10366 P000.0021;11089 P000.0022;13526 P000.0023;13901 P000.0024;10293 P000.0034;13498 P000.0010;11216 P000.0011;13992 P000.0012;14659 P000.0033;14787 P000.0014;14862 P000.0031;15076 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-941153) 8388608, degreeTerms% "02662 1;02669 -1;05560 -1;07661 -1;07794 -1;10544 -2;09652 -1;12894 -1;13736 -1;09932 -1;13111 -1;11176 -1;13939 -2;13491 -1;14837 -1;15083 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02669 P000.0035;05560 P000.0025;07661 P000.0026;07794 P000.0027;10544 P000.0028;09652 P000.0002;10544 P000.0004;12894 P000.0006;13736 P000.0008;09932 P000.0018;13111 P000.0020;11176 P000.0022;13939 P000.0024;13491 P000.0010;13939 P000.0012;14837 P000.0014;15083 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-941153) 8388608, degreeTerms% "02662 1;02669 -1;05560 -1;07661 -1;09652 -1;10544 -2;07794 -1;12894 -1;13736 -1;09932 -1;13111 -1;13491 -1;13939 -2;11176 -1;14837 -1;15083 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02669 P000.0035;05560 P000.0025;07661 P000.0026;07794 P000.0027;10544 P000.0028;09652 P000.0002;10544 P000.0004;12894 P000.0006;13736 P000.0008;09932 P000.0018;13111 P000.0020;11176 P000.0022;13939 P000.0024;13491 P000.0010;13939 P000.0012;14837 P000.0014;15083 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5194211) 67108864, degreeTerms% "02662 1;02665 -1;06242 -1;07794 -1;09652 -1;10544 -1;12556 -1;12894 -2;13736 -1;10300 -1;11176 -1;13491 -1;13939 -1;14681 -1;14837 -2;15083 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02665 P000.0035;06242 P000.0032;07794 P000.0027;09652 P000.0036;10544 P000.0028;12556 P000.0005;12894 P000.0006;12894 P000.0007;13736 P000.0008;10300 P000.0021;11176 P000.0022;13491 P000.0037;13939 P000.0024;14681 P000.0038;14837 P000.0014;14837 P000.0015;15083 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5194211) 67108864, degreeTerms% "02662 1;02665 -1;06242 -1;09652 -1;07794 -1;10544 -1;12556 -1;12894 -2;13736 -1;10300 -1;13491 -1;11176 -1;13939 -1;14681 -1;14837 -2;15083 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02665 P000.0035;06242 P000.0032;07794 P000.0027;09652 P000.0036;10544 P000.0028;12556 P000.0005;12894 P000.0006;12894 P000.0007;13736 P000.0008;10300 P000.0021;11176 P000.0022;13491 P000.0037;13939 P000.0024;14681 P000.0038;14837 P000.0014;14837 P000.0015;15083 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1859507) 67108864, degreeTerms% "02662 1;02663 -1;08320 -1;09932 -2;13111 -1;10300 -2;11176 -2;13491 -2;13939 -2;14681 -1;14837 -2;15083 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02663 P000.0000;08320 P000.0017;09932 P000.0018;09932 P000.0019;13111 P000.0020;10300 P000.0021;11176 P000.0022;13491 P000.0037;13939 P000.0024;10300 P000.0009;13491 P000.0010;11176 P000.0011;13939 P000.0012;14681 P000.0038;14837 P000.0014;14837 P000.0015;15083 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2290909) 67108864, degreeTerms% "02675 1;02690 -1;05567 -1;07665 -1;07815 -1;10558 -1;09659 -1;10586 -1;12901 -1;13741 -1;09918 -1;13075 -1;11189 -1;13958 -1;13484 -1;13907 -1;14851 -1;15088 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02690 P000.0000;05567 P000.0025;07665 P000.0026;07815 P000.0027;10558 P000.0028;09659 P000.0002;10586 P000.0004;12901 P000.0006;13741 P000.0008;09918 P000.0018;13075 P000.0039;11189 P000.0022;13958 P000.0024;13484 P000.0010;13907 P000.0012;14851 P000.0014;15088 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3637865) 33554432, degreeTerms% "02675 1;02685 -1;05595 -1;07665 -1;09692 -1;10558 -1;07762 -1;10586 -1;12935 -1;13741 -1;09841 -1;13075 -1;13585 -1;13958 -1;11095 -1;13907 -1;14805 -1;15088 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02685 P000.0000;05595 P000.0029;07665 P000.0026;09692 P000.0036;10558 P000.0028;07762 P000.0003;10586 P000.0004;12935 P000.0007;13741 P000.0008;09841 P000.0019;13075 P000.0039;13585 P000.0023;13958 P000.0024;11095 P000.0011;13907 P000.0012;14805 P000.0015;15088 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7555093) 67108864, degreeTerms% "02675 1;02681 -1;06389 -1;07815 -1;09692 -1;10558 -1;12559 -1;12901 -1;12935 -1;13741 -1;10392 -1;11189 -1;13585 -1;13958 -1;14670 -1;14851 -1;14805 -1;15088 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02681 P000.0000;06389 P000.0032;07815 P000.0027;09692 P000.0036;10558 P000.0028;12559 P000.0005;12901 P000.0006;12935 P000.0007;13741 P000.0008;10392 P000.0040;11189 P000.0022;13585 P000.0023;13958 P000.0024;14670 P000.0041;14851 P000.0014;14805 P000.0015;15088 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (612305) 33554432, degreeTerms% "02675 1;02678 -1;06235 -1;09659 -1;07762 -1;10586 -1;12559 -1;12901 -1;12935 -1;13741 -1;10288 -1;13484 -1;11095 -1;13907 -1;14670 -1;14851 -1;14805 -1;15088 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02678 P000.0000;06235 P000.0001;09659 P000.0002;07762 P000.0003;10586 P000.0004;12559 P000.0005;12901 P000.0006;12935 P000.0007;13741 P000.0008;10288 P000.0009;13484 P000.0010;11095 P000.0011;13907 P000.0012;14670 P000.0041;14851 P000.0014;14805 P000.0015;15088 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (8381613) 67108864, degreeTerms% "02675 1;02676 -1;08260 -1;09918 -1;09841 -1;13075 -1;10392 -1;11189 -1;13585 -1;13958 -1;10288 -1;13484 -1;11095 -1;13907 -1;14670 -1;14851 -1;14805 -1;15088 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02676 P000.0000;08260 P000.0042;09918 P000.0018;09841 P000.0019;13075 P000.0039;10392 P000.0040;11189 P000.0022;13585 P000.0023;13958 P000.0024;10288 P000.0009;13484 P000.0010;11095 P000.0011;13907 P000.0012;14670 P000.0041;14851 P000.0014;14805 P000.0015;15088 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2385727) 67108864, degreeTerms% "02696 1;02711 -1;05574 -1;07672 -1;07801 -1;10572 -1;09638 -1;10649 -1;12908 -1;13762 -1;09939 -1;13115 -1;11183 -1;13946 -1;13472 -1;13978 -1;14844 -1;15095 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02711 P000.0000;05574 P000.0025;07672 P000.0026;07801 P000.0027;10572 P000.0028;09638 P000.0002;10649 P000.0004;12908 P000.0006;13762 P000.0008;09939 P000.0018;13115 P000.0020;11183 P000.0022;13946 P000.0024;13472 P000.0010;13978 P000.0012;14844 P000.0014;15095 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (265719) 4194304, degreeTerms% "02696 1;02706 -1;05658 -1;07672 -1;09720 -1;10572 -1;07828 -1;10649 -1;12972 -1;13762 -1;10037 -1;13115 -1;13573 -1;13946 -1;11209 -1;13978 -1;14862 -1;15095 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02706 P000.0000;05658 P000.0029;07672 P000.0026;09720 P000.0030;10572 P000.0028;07828 P000.0003;10649 P000.0004;12972 P000.0007;13762 P000.0008;10037 P000.0019;13115 P000.0020;13573 P000.0023;13946 P000.0024;11209 P000.0011;13978 P000.0012;14862 P000.0015;15095 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1247505) 67108864, degreeTerms% "02696 1;02702 -1;06284 -1;07801 -1;09720 -1;10572 -1;12521 -1;12908 -1;12972 -1;13762 -1;10347 -1;11183 -1;13573 -1;13946 -1;14659 -1;14844 -1;14862 -1;15095 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02702 P000.0000;06284 P000.0032;07801 P000.0027;09720 P000.0030;10572 P000.0028;12521 P000.0043;12908 P000.0006;12972 P000.0007;13762 P000.0008;10347 P000.0040;11183 P000.0022;13573 P000.0023;13946 P000.0024;14659 P000.0013;14844 P000.0014;14862 P000.0015;15095 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (983953) 67108864, degreeTerms% "02696 1;02699 -1;06214 -1;09638 -1;07828 -1;10649 -1;12521 -1;12908 -1;12972 -1;13762 -1;10281 -1;13472 -1;11209 -1;13978 -1;14659 -1;14844 -1;14862 -1;15095 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02699 P000.0000;06214 P000.0001;09638 P000.0002;07828 P000.0003;10649 P000.0004;12521 P000.0043;12908 P000.0006;12972 P000.0007;13762 P000.0008;10281 P000.0034;13472 P000.0010;11209 P000.0011;13978 P000.0012;14659 P000.0013;14844 P000.0014;14862 P000.0015;15095 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4865907) 67108864, degreeTerms% "02696 1;02697 -1;08325 -1;09939 -1;10037 -1;13115 -1;10347 -1;11183 -1;13573 -1;13946 -1;10281 -1;13472 -1;11209 -1;13978 -1;14659 -1;14844 -1;14862 -1;15095 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02697 P000.0000;08325 P000.0017;09939 P000.0018;10037 P000.0019;13115 P000.0020;10347 P000.0040;11183 P000.0022;13573 P000.0023;13946 P000.0024;10281 P000.0034;13472 P000.0010;11209 P000.0011;13978 P000.0012;14659 P000.0013;14844 P000.0014;14862 P000.0015;15095 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-354545) 67108864, degreeTerms% "02717 1;02732 -1;05581 -1;07678 -1;07749 -1;10579 -1;09666 -1;10684 -1;12929 -1;13769 -1;09799 -1;13055 -1;11076 -1;13895 -1;13599 -1;14038 -1;14780 -1;15102 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02732 P000.0000;05581 P000.0025;07678 P000.0026;07749 P000.0027;10579 P000.0028;09666 P000.0002;10684 P000.0004;12929 P000.0006;13769 P000.0008;09799 P000.0018;13055 P000.0020;11076 P000.0022;13895 P000.0024;13599 P000.0010;14038 P000.0012;14780 P000.0014;15102 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (434113) 16777216, degreeTerms% "02717 1;02727 -1;05665 -1;07678 -1;09732 -1;10579 -1;07861 -1;10684 -1;12985 -1;13769 -1;09981 -1;13055 -1;13519 -1;13895 -1;11243 -1;14038 -1;14869 -1;15102 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02727 P000.0000;05665 P000.0029;07678 P000.0026;09732 P000.0030;10579 P000.0028;07861 P000.0003;10684 P000.0004;12985 P000.0007;13769 P000.0008;09981 P000.0019;13055 P000.0020;13519 P000.0023;13895 P000.0024;11243 P000.0011;14038 P000.0012;14869 P000.0031;15102 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-278359) 8388608, degreeTerms% "02717 1;02723 -1;06361 -1;07749 -1;09732 -1;10579 -1;12566 -1;12929 -1;12985 -1;13769 -1;10354 -1;11076 -1;13519 -1;13895 -1;14649 -1;14780 -1;14869 -1;15102 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02723 P000.0000;06361 P000.0032;07749 P000.0027;09732 P000.0030;10579 P000.0028;12566 P000.0005;12929 P000.0006;12985 P000.0007;13769 P000.0008;10354 P000.0021;11076 P000.0022;13519 P000.0023;13895 P000.0024;14649 P000.0044;14780 P000.0014;14869 P000.0031;15102 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-141387) 4194304, degreeTerms% "02717 1;02720 -1;06396 -1;09666 -1;07861 -1;10684 -1;12566 -1;12929 -1;12985 -1;13769 -1;10373 -1;13599 -1;11243 -1;14038 -1;14649 -1;14780 -1;14869 -1;15102 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02720 P000.0000;06396 P000.0001;09666 P000.0002;07861 P000.0003;10684 P000.0004;12566 P000.0005;12929 P000.0006;12985 P000.0007;13769 P000.0008;10373 P000.0034;13599 P000.0010;11243 P000.0011;14038 P000.0012;14649 P000.0044;14780 P000.0014;14869 P000.0031;15102 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1462855) 67108864, degreeTerms% "02717 1;02718 -1;08227 -1;09799 -1;09981 -1;13055 -1;10354 -1;11076 -1;13519 -1;13895 -1;10373 -1;13599 -1;11243 -1;14038 -1;14649 -1;14780 -1;14869 -1;15102 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02718 P000.0000;08227 P000.0017;09799 P000.0018;09981 P000.0019;13055 P000.0020;10354 P000.0021;11076 P000.0022;13519 P000.0023;13895 P000.0024;10373 P000.0034;13599 P000.0010;11243 P000.0011;14038 P000.0012;14649 P000.0044;14780 P000.0014;14869 P000.0031;15102 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (109457) 2097152, degreeTerms% "02738 1;02745 -1;05602 -1;07691 -1;07775 -1;10600 -2;09699 -1;12941 -1;13776 -1;09827 -1;13089 -1;11108 -1;13926 -2;13552 -1;14819 -1;15109 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02745 P000.0035;05602 P000.0025;07691 P000.0026;07775 P000.0027;10600 P000.0028;09699 P000.0002;10600 P000.0004;12941 P000.0006;13776 P000.0008;09827 P000.0018;13089 P000.0020;11108 P000.0022;13926 P000.0024;13552 P000.0045;13926 P000.0012;14819 P000.0014;15109 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (109457) 2097152, degreeTerms% "02738 1;02745 -1;05602 -1;07691 -1;09699 -1;10600 -2;07775 -1;12941 -1;13776 -1;09827 -1;13089 -1;13552 -1;13926 -2;11108 -1;14819 -1;15109 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02745 P000.0035;05602 P000.0025;07691 P000.0026;07775 P000.0027;10600 P000.0028;09699 P000.0002;10600 P000.0004;12941 P000.0006;13776 P000.0008;09827 P000.0018;13089 P000.0020;11108 P000.0022;13926 P000.0024;13552 P000.0045;13926 P000.0012;14819 P000.0014;15109 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-80925) 16777216, degreeTerms% "02738 1;02741 -1;06375 -1;07775 -1;09699 -1;10600 -1;12573 -1;12941 -2;13776 -1;10359 -1;11108 -1;13552 -1;13926 -1;14654 -1;14819 -2;15109 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02741 P000.0035;06375 P000.0032;07775 P000.0027;09699 P000.0036;10600 P000.0028;12573 P000.0005;12941 P000.0006;12941 P000.0007;13776 P000.0008;10359 P000.0040;11108 P000.0022;13552 P000.0023;13926 P000.0024;14654 P000.0044;14819 P000.0014;14819 P000.0015;15109 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-80925) 16777216, degreeTerms% "02738 1;02741 -1;06375 -1;09699 -1;07775 -1;10600 -1;12573 -1;12941 -2;13776 -1;10359 -1;13552 -1;11108 -1;13926 -1;14654 -1;14819 -2;15109 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02741 P000.0035;06375 P000.0032;07775 P000.0027;09699 P000.0036;10600 P000.0028;12573 P000.0005;12941 P000.0006;12941 P000.0007;13776 P000.0008;10359 P000.0040;11108 P000.0022;13552 P000.0023;13926 P000.0024;14654 P000.0044;14819 P000.0014;14819 P000.0015;15109 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (680935) 67108864, degreeTerms% "02738 1;02739 -1;08234 -1;09827 -2;13089 -1;10359 -2;11108 -2;13552 -2;13926 -2;14654 -1;14819 -2;15109 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02739 P000.0000;08234 P000.0017;09827 P000.0018;09827 P000.0019;13089 P000.0020;10359 P000.0040;11108 P000.0022;13552 P000.0023;13926 P000.0024;10359 P000.0034;13552 P000.0045;11108 P000.0011;13926 P000.0012;14654 P000.0044;14819 P000.0014;14819 P000.0015;15109 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (16403425) 67108864, degreeTerms% "02751 1;02766 -1;05609 -1;07700 -1;07768 -1;10614 -1;09678 -1;10698 -1;12947 -1;13795 -1;09848 -1;13082 -1;11102 -1;13914 -1;13578 -1;14018 -1;14812 -1;15114 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02766 P000.0000;05609 P000.0025;07700 P000.0026;07768 P000.0027;10614 P000.0028;09678 P000.0002;10698 P000.0004;12947 P000.0006;13795 P000.0008;09848 P000.0018;13082 P000.0020;11102 P000.0022;13914 P000.0024;13578 P000.0010;14018 P000.0012;14812 P000.0014;15114 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3350833) 33554432, degreeTerms% "02751 1;02761 -1;05672 -1;07700 -1;09725 -1;10614 -1;07854 -1;10698 -1;12991 -1;13795 -1;10002 -1;13082 -1;13538 -1;13914 -1;11236 -1;14018 -1;14876 -1;15114 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02761 P000.0000;05672 P000.0029;07700 P000.0026;09725 P000.0036;10614 P000.0028;07854 P000.0003;10698 P000.0004;12991 P000.0007;13795 P000.0008;10002 P000.0019;13082 P000.0020;13538 P000.0023;13914 P000.0024;11236 P000.0011;14018 P000.0012;14876 P000.0015;15114 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6261475) 67108864, degreeTerms% "02751 1;02757 -1;06277 -1;07768 -1;09725 -1;10614 -1;12538 -1;12947 -1;12991 -1;13795 -1;10319 -1;11102 -1;13538 -1;13914 -1;14666 -1;14812 -1;14876 -1;15114 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02757 P000.0000;06277 P000.0032;07768 P000.0027;09725 P000.0036;10614 P000.0028;12538 P000.0046;12947 P000.0006;12991 P000.0007;13795 P000.0008;10319 P000.0040;11102 P000.0022;13538 P000.0023;13914 P000.0024;14666 P000.0044;14812 P000.0014;14876 P000.0015;15114 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (334943) 8388608, degreeTerms% "02751 1;02754 -1;06291 -1;09678 -1;07854 -1;10698 -1;12538 -1;12947 -1;12991 -1;13795 -1;10326 -1;13578 -1;11236 -1;14018 -1;14666 -1;14812 -1;14876 -1;15114 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02754 P000.0000;06291 P000.0001;09678 P000.0002;07854 P000.0003;10698 P000.0004;12538 P000.0046;12947 P000.0006;12991 P000.0007;13795 P000.0008;10326 P000.0034;13578 P000.0010;11236 P000.0011;14018 P000.0012;14666 P000.0044;14812 P000.0014;14876 P000.0015;15114 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2003157) 16777216, degreeTerms% "02751 1;02752 -1;08267 -1;09848 -1;10002 -1;13082 -1;10319 -1;11102 -1;13538 -1;13914 -1;10326 -1;13578 -1;11236 -1;14018 -1;14666 -1;14812 -1;14876 -1;15114 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02752 P000.0000;08267 P000.0017;09848 P000.0018;10002 P000.0019;13082 P000.0020;10319 P000.0040;11102 P000.0022;13538 P000.0023;13914 P000.0024;10326 P000.0034;13578 P000.0010;11236 P000.0011;14018 P000.0012;14666 P000.0044;14812 P000.0014;14876 P000.0015;15114 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7170113) 67108864, degreeTerms% "02772 1;02779 -1;05679 -1;07707 -1;07841 -1;10719 -2;09706 -1;13004 -1;13821 -1;10044 -1;13127 -1;11230 -1;14006 -2;13566 -1;14869 -1;15121 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02779 P000.0035;05679 P000.0025;07707 P000.0026;07841 P000.0027;10719 P000.0028;09706 P000.0002;10719 P000.0004;13004 P000.0006;13821 P000.0008;10044 P000.0018;13127 P000.0020;11230 P000.0022;14006 P000.0024;13566 P000.0010;14006 P000.0012;14869 P000.0014;15121 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7170113) 67108864, degreeTerms% "02772 1;02779 -1;05679 -1;07707 -1;09706 -1;10719 -2;07841 -1;13004 -1;13821 -1;10044 -1;13127 -1;13566 -1;14006 -2;11230 -1;14869 -1;15121 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02779 P000.0035;05679 P000.0025;07707 P000.0026;07841 P000.0027;10719 P000.0028;09706 P000.0002;10719 P000.0004;13004 P000.0006;13821 P000.0008;10044 P000.0018;13127 P000.0020;11230 P000.0022;14006 P000.0024;13566 P000.0010;14006 P000.0012;14869 P000.0014;15121 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7412937) 67108864, degreeTerms% "02772 1;02775 -1;06256 -1;07841 -1;09706 -1;10719 -1;12516 -1;13004 -2;13821 -1;10307 -1;11230 -1;13566 -1;14006 -1;14649 -1;14869 -2;15121 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02775 P000.0035;06256 P000.0032;07841 P000.0027;09706 P000.0036;10719 P000.0028;12516 P000.0046;13004 P000.0006;13004 P000.0007;13821 P000.0008;10307 P000.0040;11230 P000.0022;13566 P000.0037;14006 P000.0024;14649 P000.0047;14869 P000.0014;14869 P000.0015;15121 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7412937) 67108864, degreeTerms% "02772 1;02775 -1;06256 -1;09706 -1;07841 -1;10719 -1;12516 -1;13004 -2;13821 -1;10307 -1;13566 -1;11230 -1;14006 -1;14649 -1;14869 -2;15121 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02775 P000.0035;06256 P000.0032;07841 P000.0027;09706 P000.0036;10719 P000.0028;12516 P000.0046;13004 P000.0006;13004 P000.0007;13821 P000.0008;10307 P000.0040;11230 P000.0022;13566 P000.0037;14006 P000.0024;14649 P000.0047;14869 P000.0014;14869 P000.0015;15121 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8624431) 67108864, degreeTerms% "02772 1;02773 -1;08332 -1;10044 -2;13127 -1;10307 -2;11230 -2;13566 -2;14006 -2;14649 -1;14869 -2;15121 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02773 P000.0000;08332 P000.0017;10044 P000.0018;10044 P000.0019;13127 P000.0020;10307 P000.0040;11230 P000.0022;13566 P000.0037;14006 P000.0024;10307 P000.0034;13566 P000.0010;11230 P000.0011;14006 P000.0012;14649 P000.0047;14869 P000.0014;14869 P000.0015;15121 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6188397) 67108864, degreeTerms% "02785 1;02800 -1;05686 -1;07867 -1;07911 -1;10726 -1;10051 -1;11256 -1;13139 -1;14051 -1;10112 -1;13189 -1;11340 -1;14102 -1;14600 -1;14880 -1;14955 -1;15288 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02800 P000.0048;05686 P000.0049;07867 P000.0050;07911 P000.0051;10726 P000.0052;10051 P000.0053;11256 P000.0054;13139 P000.0055;14051 P000.0056;10112 P000.0057;13189 P000.0058;11340 P000.0059;14102 P000.0060;14600 P000.0061;14880 P000.0062;14955 P000.0063;15288 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1953025) 33554432, degreeTerms% "02785 1;02795 -1;06403 -1;07867 -1;10216 -1;10726 -1;10411 -1;11256 -1;13623 -1;14051 -1;12646 -1;13189 -1;13661 -1;14102 -1;14684 -1;14880 -1;15126 -1;15288 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02795 P000.0048;06403 P000.0065;07867 P000.0050;10216 P000.0066;10726 P000.0052;10411 P000.0067;11256 P000.0054;13623 P000.0068;14051 P000.0056;12646 P000.0069;13189 P000.0058;13661 P000.0070;14102 P000.0060;14684 P000.0071;14880 P000.0062;15126 P000.0072;15288 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-26487) 524288, degreeTerms% "02785 1;02791 -1;06585 -1;07911 -1;10216 -1;10726 -1;12586 -1;13139 -1;13623 -1;14051 -1;10656 -1;11340 -1;13661 -1;14102 -1;14780 -1;14955 -1;15126 -1;15288 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02791 P000.0048;06585 P000.0073;07911 P000.0051;10216 P000.0066;10726 P000.0052;12586 P000.0074;13139 P000.0055;13623 P000.0068;14051 P000.0056;10656 P000.0075;11340 P000.0059;13661 P000.0070;14102 P000.0060;14780 P000.0076;14955 P000.0063;15126 P000.0072;15288 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-855855) 16777216, degreeTerms% "02785 1;02788 -1;08803 -1;10051 -1;10411 -1;11256 -1;12586 -1;13139 -1;13623 -1;14051 -1;13599 -1;14600 -1;14684 -1;14880 -1;14780 -1;14955 -1;15126 -1;15288 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02788 P000.0048;08803 P000.0077;10051 P000.0053;10411 P000.0067;11256 P000.0054;12586 P000.0074;13139 P000.0055;13623 P000.0068;14051 P000.0056;13599 P000.0078;14600 P000.0061;14684 P000.0071;14880 P000.0062;14780 P000.0076;14955 P000.0063;15126 P000.0072;15288 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3958627) 67108864, degreeTerms% "02785 1;02786 -1;08838 -1;10112 -1;12646 -1;13189 -1;10656 -1;11340 -1;13661 -1;14102 -1;13599 -1;14600 -1;14684 -1;14880 -1;14780 -1;14955 -1;15126 -1;15288 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02786 P000.0048;08838 P000.0079;10112 P000.0057;12646 P000.0069;13189 P000.0058;10656 P000.0075;11340 P000.0059;13661 P000.0070;14102 P000.0060;13599 P000.0078;14600 P000.0061;14684 P000.0071;14880 P000.0062;14780 P000.0076;14955 P000.0063;15126 P000.0072;15288 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1218457) 33554432, degreeTerms% "02806 1;02815 -1;05693 -1;07873 -2;10733 -1;10063 -2;11268 -2;13145 -2;14057 -2;14610 -1;14899 -2;15295 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02815 P000.0080;05693 P000.0049;07873 P000.0050;07873 P000.0051;10733 P000.0052;10063 P000.0053;11268 P000.0054;13145 P000.0055;14057 P000.0056;10063 P000.0057;13145 P000.0058;11268 P000.0059;14057 P000.0060;14610 P000.0081;14899 P000.0062;14899 P000.0082;15295 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1106539) 67108864, degreeTerms% "02806 1;02810 -1;06431 -1;07873 -1;10221 -1;10733 -1;10446 -1;11268 -1;13628 -2;14057 -2;12593 -1;13145 -1;14695 -1;14899 -1;15133 -1;15295 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02810 P000.0080;06431 P000.0065;07873 P000.0050;10221 P000.0066;10733 P000.0052;10446 P000.0067;11268 P000.0054;13628 P000.0068;14057 P000.0056;12593 P000.0069;13145 P000.0058;13628 P000.0070;14057 P000.0060;14695 P000.0071;14899 P000.0062;15133 P000.0072;15295 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1106539) 67108864, degreeTerms% "02806 1;02810 -1;06431 -1;07873 -1;10221 -1;10733 -1;12593 -1;13145 -1;13628 -2;14057 -2;10446 -1;11268 -1;14695 -1;14899 -1;15133 -1;15295 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02810 P000.0080;06431 P000.0065;07873 P000.0050;10221 P000.0066;10733 P000.0052;10446 P000.0067;11268 P000.0054;13628 P000.0068;14057 P000.0056;12593 P000.0069;13145 P000.0058;13628 P000.0070;14057 P000.0060;14695 P000.0071;14899 P000.0062;15133 P000.0072;15295 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-385683) 8388608, degreeTerms% "02806 1;02807 -1;08810 -1;10063 -1;10446 -1;11268 -1;12593 -1;13145 -1;13628 -1;14057 -1;13606 -1;14610 -1;14695 -2;14899 -2;15133 -1;15295 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02807 P000.0080;08810 P000.0077;10063 P000.0053;10446 P000.0067;11268 P000.0054;12593 P000.0074;13145 P000.0055;13628 P000.0068;14057 P000.0056;13606 P000.0078;14610 P000.0081;14695 P000.0071;14899 P000.0062;14695 P000.0076;14899 P000.0082;15133 P000.0072;15295 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-385683) 8388608, degreeTerms% "02806 1;02807 -1;08810 -1;10063 -1;12593 -1;13145 -1;10446 -1;11268 -1;13628 -1;14057 -1;13606 -1;14610 -1;14695 -2;14899 -2;15133 -1;15295 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02807 P000.0080;08810 P000.0077;10063 P000.0053;10446 P000.0067;11268 P000.0054;12593 P000.0074;13145 P000.0055;13628 P000.0068;14057 P000.0056;13606 P000.0078;14610 P000.0081;14695 P000.0071;14899 P000.0062;14695 P000.0076;14899 P000.0082;15133 P000.0072;15295 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2614087) 33554432, degreeTerms% "02819 1;02834 -1;05698 -1;07879 -1;07923 -1;10745 -1;10058 -1;11262 -1;13151 -1;14064 -1;10117 -1;13202 -1;11353 -1;14122 -1;14605 -1;14892 -1;14967 -1;15300 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02834 P000.0048;05698 P000.0049;07879 P000.0050;07923 P000.0051;10745 P000.0052;10058 P000.0053;11262 P000.0054;13151 P000.0055;14064 P000.0056;10117 P000.0083;13202 P000.0058;11353 P000.0059;14122 P000.0060;14605 P000.0084;14892 P000.0062;14967 P000.0063;15300 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2804143) 67108864, degreeTerms% "02819 1;02829 -1;06438 -1;07879 -1;10226 -1;10745 -1;10439 -1;11262 -1;13635 -1;14064 -1;12657 -1;13202 -1;13675 -1;14122 -1;14688 -1;14892 -1;15138 -1;15300 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02829 P000.0048;06438 P000.0065;07879 P000.0050;10226 P000.0066;10745 P000.0052;10439 P000.0067;11262 P000.0054;13635 P000.0068;14064 P000.0056;12657 P000.0069;13202 P000.0058;13675 P000.0070;14122 P000.0060;14688 P000.0071;14892 P000.0062;15138 P000.0072;15300 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1152675) 16777216, degreeTerms% "02819 1;02825 -1;06599 -1;07923 -1;10226 -1;10745 -1;12600 -1;13151 -1;13635 -1;14064 -1;10663 -1;11353 -1;13675 -1;14122 -1;14787 -1;14967 -1;15138 -1;15300 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02825 P000.0048;06599 P000.0073;07923 P000.0051;10226 P000.0066;10745 P000.0052;12600 P000.0074;13151 P000.0055;13635 P000.0068;14064 P000.0056;10663 P000.0075;11353 P000.0059;13675 P000.0070;14122 P000.0060;14787 P000.0076;14967 P000.0063;15138 P000.0072;15300 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1941477) 33554432, degreeTerms% "02819 1;02822 -1;08677 -1;10058 -1;10439 -1;11262 -1;12600 -1;13151 -1;13635 -1;14064 -1;13498 -1;14605 -1;14688 -1;14892 -1;14787 -1;14967 -1;15138 -1;15300 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02822 P000.0048;08677 P000.0077;10058 P000.0053;10439 P000.0067;11262 P000.0054;12600 P000.0074;13151 P000.0055;13635 P000.0068;14064 P000.0056;13498 P000.0078;14605 P000.0084;14688 P000.0071;14892 P000.0062;14787 P000.0076;14967 P000.0063;15138 P000.0072;15300 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1720943) 33554432, degreeTerms% "02819 1;02820 -1;08845 -1;10117 -1;12657 -1;13202 -1;10663 -1;11353 -1;13675 -1;14122 -1;13498 -1;14605 -1;14688 -1;14892 -1;14787 -1;14967 -1;15138 -1;15300 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02820 P000.0048;08845 P000.0079;10117 P000.0083;12657 P000.0069;13202 P000.0058;10663 P000.0075;11353 P000.0059;13675 P000.0070;14122 P000.0060;13498 P000.0078;14605 P000.0084;14688 P000.0071;14892 P000.0062;14787 P000.0076;14967 P000.0063;15138 P000.0072;15300 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2733819) 67108864, degreeTerms% "02840 1;02855 -1;05705 -1;07885 -1;07917 -1;10752 -1;10077 -1;11275 -1;13158 -1;14070 -1;10063 -1;13195 -1;11307 -1;14115 -1;14610 -1;14906 -1;14962 -1;15307 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02855 P000.0048;05705 P000.0049;07885 P000.0050;07917 P000.0051;10752 P000.0052;10077 P000.0053;11275 P000.0054;13158 P000.0055;14070 P000.0056;10063 P000.0083;13195 P000.0058;11307 P000.0059;14115 P000.0060;14610 P000.0085;14906 P000.0062;14962 P000.0082;15307 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (126037) 8388608, degreeTerms% "02840 1;02850 -1;06445 -1;07885 -1;10233 -1;10752 -1;10453 -1;11275 -1;13642 -1;14070 -1;12650 -1;13195 -1;13668 -1;14115 -1;14702 -1;14906 -1;15145 -1;15307 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02850 P000.0048;06445 P000.0065;07885 P000.0050;10233 P000.0066;10752 P000.0052;10453 P000.0067;11275 P000.0054;13642 P000.0068;14070 P000.0056;12650 P000.0069;13195 P000.0058;13668 P000.0070;14115 P000.0060;14702 P000.0071;14906 P000.0062;15145 P000.0072;15307 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3130931) 67108864, degreeTerms% "02840 1;02846 -1;06592 -1;07917 -1;10233 -1;10752 -1;12607 -1;13158 -1;13642 -1;14070 -1;10628 -1;11307 -1;13668 -1;14115 -1;14727 -1;14962 -1;15145 -1;15307 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02846 P000.0048;06592 P000.0073;07917 P000.0051;10233 P000.0066;10752 P000.0052;12607 P000.0074;13158 P000.0055;13642 P000.0068;14070 P000.0056;10628 P000.0075;11307 P000.0059;13668 P000.0070;14115 P000.0060;14727 P000.0076;14962 P000.0082;15145 P000.0072;15307 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3059683) 67108864, degreeTerms% "02840 1;02843 -1;08817 -1;10077 -1;10453 -1;11275 -1;12607 -1;13158 -1;13642 -1;14070 -1;13505 -1;14610 -1;14702 -1;14906 -1;14727 -1;14962 -1;15145 -1;15307 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02843 P000.0048;08817 P000.0077;10077 P000.0053;10453 P000.0067;11275 P000.0054;12607 P000.0074;13158 P000.0055;13642 P000.0068;14070 P000.0056;13505 P000.0086;14610 P000.0085;14702 P000.0071;14906 P000.0062;14727 P000.0076;14962 P000.0082;15145 P000.0072;15307 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1481571) 67108864, degreeTerms% "02840 1;02841 -1;08684 -1;10063 -1;12650 -1;13195 -1;10628 -1;11307 -1;13668 -1;14115 -1;13505 -1;14610 -1;14702 -1;14906 -1;14727 -1;14962 -1;15145 -1;15307 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02841 P000.0048;08684 P000.0079;10063 P000.0083;12650 P000.0069;13195 P000.0058;10628 P000.0075;11307 P000.0059;13668 P000.0070;14115 P000.0060;13505 P000.0086;14610 P000.0085;14702 P000.0071;14906 P000.0062;14727 P000.0076;14962 P000.0082;15145 P000.0072;15307 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-861731) 16777216, degreeTerms% "02861 1;02876 -1;05719 -1;07892 -1;07930 -1;10759 -1;10084 -1;11281 -1;13164 -1;14076 -1;10124 -1;13208 -1;11360 -1;14129 -1;14615 -1;14920 -1;14995 -1;15338 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02876 P000.0048;05719 P000.0049;07892 P000.0050;07930 P000.0051;10759 P000.0052;10084 P000.0053;11281 P000.0054;13164 P000.0055;14076 P000.0056;10124 P000.0057;13208 P000.0058;11360 P000.0059;14129 P000.0060;14615 P000.0081;14920 P000.0062;14995 P000.0063;15338 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2717631) 67108864, degreeTerms% "02861 1;02871 -1;06410 -1;07892 -1;10221 -1;10759 -1;10418 -1;11281 -1;13628 -1;14076 -1;12650 -1;13208 -1;13682 -1;14129 -1;14702 -1;14920 -1;15176 -1;15338 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02871 P000.0048;06410 P000.0065;07892 P000.0050;10221 P000.0087;10759 P000.0052;10418 P000.0067;11281 P000.0054;13628 P000.0088;14076 P000.0056;12650 P000.0089;13208 P000.0058;13682 P000.0070;14129 P000.0060;14702 P000.0090;14920 P000.0062;15176 P000.0072;15338 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01136
end
