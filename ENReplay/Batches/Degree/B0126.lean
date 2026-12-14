module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08064
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (957903) 67108864, degreeTerms% "06903 1;06904 -1;25108 -1;25293 -1;25466 -1;25556 -1;28729 -1;28873 -1;29435 -1;29604 -1;28738 -1;28882 -1;29445 -1;29614 -1;31560 -1;31608 -1;31950 -1;32008 -1;32436 -1;32494 -1;32978 -1;33047 -1;33684 -1;33775 -1;34219 -1;34324 -1;33694 -1;33785 -1;34230 -1;34335 -1;34481 -1;34553 -1;34615 -1;34665 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06904 B08064.0;25108 B08064.1;25293 B08064.2;25466 B08064.3;25556 B08064.4;28729 B08064.5;28873 B08064.6;29435 B08064.7;29604 B08064.8;28738 B08064.9;28882 B08064.10;29445 B08064.11;29614 B08064.12;31560 B08064.13;31608 B08064.14;31950 B08064.15;32008 B08064.16;32436 B08064.17;32494 B08064.18;32978 B08064.19;33047 B08064.20;33684 B08064.21;33775 B08064.22;34219 B08064.23;34324 B08064.24;33694 B08064.25;33785 B08064.26;34230 B08064.27;34335 B08064.28;34481 B08064.29;34553 B08064.30;34615 B08064.31;34665 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-881577) 67108864, degreeTerms% "03475 1;03479 -1;06915 -1;08202 -1;10831 -2;11737 -2;14214 -1;14470 -1;13144 -1;14557 -1;14961 -2;15365 -2;15613 -1;15783 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03479 B08064.33;06915 B08064.0;08202 B08064.34;10831 B08064.35;11737 B08064.36;10831 B08064.37;11737 B08064.38;14214 B08064.39;14470 B08064.40;13144 B08064.41;14557 B08064.42;14961 B08064.43;15365 B08064.44;14961 B08064.45;15365 B08064.46;15613 B08064.47;15783 B08064.48"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-306261) 33554432, degreeTerms% "03475 1;03478 -1;06997 -1;08202 -1;10922 -2;11737 -2;14286 -1;14470 -1;13322 -1;14557 -1;15074 -2;15365 -2;15681 -1;15783 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03478 B08064.33;06997 B08064.49;08202 B08064.34;10922 B08064.50;11737 B08064.36;10922 B08064.51;11737 B08064.38;14286 B08064.52;14470 B08064.40;13322 B08064.53;14557 B08064.42;15074 B08064.54;15365 B08064.44;15074 B08064.55;15365 B08064.46;15681 B08064.56;15783 B08064.48"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-702879) 67108864, degreeTerms% "03475 1;03477 -1;09080 -1;10831 -1;10922 -1;11737 -1;13448 -1;14214 -1;14286 -1;14470 -1;13969 -1;14961 -1;15074 -1;15365 -1;15490 -1;15613 -1;15681 -1;15783 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03477 B08064.57;09080 B08064.58;10831 B08064.35;10922 B08064.50;11737 B08064.36;13448 B08064.59;14214 B08064.39;14286 B08064.52;14470 B08064.40;13969 B08064.60;14961 B08064.43;15074 B08064.54;15365 B08064.44;15490 B08064.61;15613 B08064.47;15681 B08064.56;15783 B08064.48"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-702879) 67108864, degreeTerms% "03475 1;03477 -1;09080 -1;10831 -1;10922 -1;11737 -1;13448 -1;14214 -1;14286 -1;14470 -1;13969 -1;14961 -1;15074 -1;15365 -1;15490 -1;15613 -1;15681 -1;15783 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03475 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-515321) 16777216, degreeTerms% "03475 1;03476 -1;12023 -1;13144 -1;13322 -1;14557 -1;13969 -2;14961 -2;15074 -2;15365 -2;15490 -1;15613 -1;15681 -1;15783 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03476 B08064.33;12023 B08064.62;13144 B08064.41;13322 B08064.53;14557 B08064.42;13969 B08064.60;14961 B08064.43;15074 B08064.54;15365 B08064.44;13969 B08064.63;14961 B08064.45;15074 B08064.55;15365 B08064.46;15490 B08064.61;15613 B08064.47;15681 B08064.56;15783 B08064.48"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1182985) 33554432, degreeTerms% "06910 1;06915 -1;16656 -1;17433 -1;18808 -2;19871 -2;23145 -1;23464 -1;22435 -1;24436 -1;26394 -2;27259 -2;30728 -1;31266 -1;25294 -1;25564 -1;28891 -2;29624 -2;31609 -1;32009 -1;32495 -1;33048 -1;33786 -2;34336 -2;34554 -1;34666 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06915 B08064.0;16656 B08064.64;17433 B08064.65;18808 B08064.66;19871 B08064.67;18808 B08064.68;19871 B08064.69;23145 B08064.70;23464 B08064.71;22435 B08064.72;24436 B08064.73;26394 B08064.74;27259 B08064.75;26394 B08064.76;27259 B08064.77;30728 B08064.78;31266 B08064.79;25294 B08064.2;25564 B08064.4;28891 B08064.6;29624 B08064.8;28891 B08064.10;29624 B08064.12;31609 B08064.80;32009 B08064.81;32495 B08064.18;33048 B08064.20;33786 B08064.22;34336 B08064.24;33786 B08064.26;34336 B08064.28;34554 B08064.30;34666 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-40309) 2097152, degreeTerms% "06910 1;06914 -1;17268 -1;17433 -1;19690 -2;19871 -2;23390 -1;23464 -1;24373 -1;24436 -1;27141 -2;27259 -2;31207 -1;31266 -1;25473 -1;25564 -1;29455 -2;29624 -2;31959 -1;32009 -1;32979 -1;33048 -1;34231 -2;34336 -2;34616 -1;34666 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06914 B08064.0;17268 B08064.82;17433 B08064.65;19690 B08064.83;19871 B08064.67;19690 B08064.84;19871 B08064.69;23390 B08064.85;23464 B08064.71;24373 B08064.86;24436 B08064.73;27141 B08064.87;27259 B08064.75;27141 B08064.88;27259 B08064.77;31207 B08064.89;31266 B08064.79;25473 B08064.3;25564 B08064.4;29455 B08064.7;29624 B08064.8;29455 B08064.11;29624 B08064.12;31959 B08064.15;32009 B08064.81;32979 B08064.19;33048 B08064.20;34231 B08064.23;34336 B08064.24;34231 B08064.27;34336 B08064.28;34616 B08064.31;34666 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-787089) 67108864, degreeTerms% "06910 1;06913 -1;18584 -1;18808 -1;19690 -1;19871 -1;22861 -1;23145 -1;23390 -1;23464 -1;26237 -1;26394 -1;27141 -1;27259 -1;30679 -1;30728 -1;31207 -1;31266 -1;28747 -1;28891 -1;29455 -1;29624 -1;31568 -1;31609 -1;31959 -1;32009 -1;33695 -1;33786 -1;34231 -1;34336 -1;34482 -1;34554 -1;34616 -1;34666 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06913 B08064.90;18584 B08064.91;18808 B08064.66;19690 B08064.83;19871 B08064.67;22861 B08064.92;23145 B08064.70;23390 B08064.85;23464 B08064.71;26237 B08064.93;26394 B08064.74;27141 B08064.87;27259 B08064.75;30679 B08064.94;30728 B08064.78;31207 B08064.89;31266 B08064.79;28747 B08064.5;28891 B08064.6;29455 B08064.7;29624 B08064.8;31568 B08064.13;31609 B08064.80;31959 B08064.15;32009 B08064.81;33695 B08064.21;33786 B08064.22;34231 B08064.23;34336 B08064.24;34482 B08064.29;34554 B08064.30;34616 B08064.31;34666 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-787089) 67108864, degreeTerms% "06910 1;06913 -1;18584 -1;18808 -1;19690 -1;19871 -1;22861 -1;23145 -1;23390 -1;23464 -1;26237 -1;26394 -1;27141 -1;27259 -1;30679 -1;30728 -1;31207 -1;31266 -1;28747 -1;28891 -1;29455 -1;29624 -1;31568 -1;31609 -1;31959 -1;32009 -1;33695 -1;33786 -1;34231 -1;34336 -1;34482 -1;34554 -1;34616 -1;34666 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-957387) 33554432, degreeTerms% "06910 1;06912 -1;21989 -1;22435 -1;24373 -1;24436 -1;26237 -2;26394 -2;27141 -2;27259 -2;30679 -1;30728 -1;31207 -1;31266 -1;32437 -1;32495 -1;32979 -1;33048 -1;33695 -2;33786 -2;34231 -2;34336 -2;34482 -1;34554 -1;34616 -1;34666 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06912 B08064.0;21989 B08064.95;22435 B08064.72;24373 B08064.86;24436 B08064.73;26237 B08064.93;26394 B08064.74;27141 B08064.87;27259 B08064.75;26237 B08064.96;26394 B08064.76;27141 B08064.88;27259 B08064.77;30679 B08064.94;30728 B08064.78;31207 B08064.89;31266 B08064.79;32437 B08064.17;32495 B08064.18;32979 B08064.19;33048 B08064.20;33695 B08064.21;33786 B08064.22;34231 B08064.23;34336 B08064.24;33695 B08064.25;33786 B08064.26;34231 B08064.27;34336 B08064.28;34482 B08064.29;34554 B08064.30;34616 B08064.31;34666 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06910 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-703887) 16777216, degreeTerms% "06910 1;06911 -1;25109 -1;25294 -1;25473 -1;25564 -1;28747 -2;28891 -2;29455 -2;29624 -2;31568 -1;31609 -1;31959 -1;32009 -1;32437 -1;32495 -1;32979 -1;33048 -1;33695 -2;33786 -2;34231 -2;34336 -2;34482 -1;34554 -1;34616 -1;34666 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06911 B08064.0;25109 B08064.1;25294 B08064.2;25473 B08064.3;25564 B08064.4;28747 B08064.5;28891 B08064.6;29455 B08064.7;29624 B08064.8;28747 B08064.9;28891 B08064.10;29455 B08064.11;29624 B08064.12;31568 B08064.13;31609 B08064.80;31959 B08064.15;32009 B08064.81;32437 B08064.17;32495 B08064.18;32979 B08064.19;33048 B08064.20;33695 B08064.21;33786 B08064.22;34231 B08064.23;34336 B08064.24;33695 B08064.25;33786 B08064.26;34231 B08064.27;34336 B08064.28;34482 B08064.29;34554 B08064.30;34616 B08064.31;34666 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-98019) 2097152, degreeTerms% "06916 1;06921 -1;16657 -1;17435 -1;18810 -2;19872 -2;23146 -1;23465 -1;22439 -1;24439 -1;26397 -2;27261 -2;30729 -1;31267 -1;25281 -1;25558 -1;28884 -2;29616 -2;31610 -1;32010 -1;32496 -1;33049 -1;33787 -2;34337 -2;34555 -1;34667 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06921 B08064.0;16657 B08064.64;17435 B08064.65;18810 B08064.66;19872 B08064.67;18810 B08064.68;19872 B08064.69;23146 B08064.70;23465 B08064.71;22439 B08064.72;24439 B08064.73;26397 B08064.74;27261 B08064.75;26397 B08064.76;27261 B08064.77;30729 B08064.78;31267 B08064.79;25281 B08064.2;25558 B08064.4;28884 B08064.6;29616 B08064.8;28884 B08064.10;29616 B08064.12;31610 B08064.14;32010 B08064.16;32496 B08064.18;33049 B08064.20;33787 B08064.22;34337 B08064.24;33787 B08064.26;34337 B08064.28;34555 B08064.30;34667 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-653231) 33554432, degreeTerms% "06916 1;06920 -1;17269 -1;17435 -1;19691 -2;19872 -2;23391 -1;23465 -1;24375 -1;24439 -1;27143 -2;27261 -2;31208 -1;31267 -1;25468 -1;25558 -1;29447 -2;29616 -2;31952 -1;32010 -1;32980 -1;33049 -1;34232 -2;34337 -2;34617 -1;34667 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06920 B08064.0;17269 B08064.82;17435 B08064.65;19691 B08064.83;19872 B08064.67;19691 B08064.84;19872 B08064.69;23391 B08064.85;23465 B08064.71;24375 B08064.86;24439 B08064.73;27143 B08064.87;27261 B08064.75;27143 B08064.88;27261 B08064.77;31208 B08064.89;31267 B08064.79;25468 B08064.3;25558 B08064.4;29447 B08064.7;29616 B08064.8;29447 B08064.11;29616 B08064.12;31952 B08064.15;32010 B08064.16;32980 B08064.19;33049 B08064.20;34232 B08064.23;34337 B08064.24;34232 B08064.27;34337 B08064.28;34617 B08064.31;34667 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1562539) 67108864, degreeTerms% "06916 1;06919 -1;18585 -1;18810 -1;19691 -1;19872 -1;22862 -1;23146 -1;23391 -1;23465 -1;26239 -1;26397 -1;27143 -1;27261 -1;30680 -1;30729 -1;31208 -1;31267 -1;28740 -1;28884 -1;29447 -1;29616 -1;31562 -1;31610 -1;31952 -1;32010 -1;33696 -1;33787 -1;34232 -1;34337 -1;34483 -1;34555 -1;34617 -1;34667 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06919 B08064.90;18585 B08064.91;18810 B08064.66;19691 B08064.83;19872 B08064.67;22862 B08064.92;23146 B08064.70;23391 B08064.85;23465 B08064.71;26239 B08064.93;26397 B08064.74;27143 B08064.87;27261 B08064.75;30680 B08064.94;30729 B08064.78;31208 B08064.89;31267 B08064.79;28740 B08064.5;28884 B08064.6;29447 B08064.7;29616 B08064.8;31562 B08064.13;31610 B08064.14;31952 B08064.15;32010 B08064.16;33696 B08064.21;33787 B08064.22;34232 B08064.23;34337 B08064.24;34483 B08064.29;34555 B08064.30;34617 B08064.31;34667 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1562539) 67108864, degreeTerms% "06916 1;06919 -1;18585 -1;18810 -1;19691 -1;19872 -1;22862 -1;23146 -1;23391 -1;23465 -1;26239 -1;26397 -1;27143 -1;27261 -1;30680 -1;30729 -1;31208 -1;31267 -1;28740 -1;28884 -1;29447 -1;29616 -1;31562 -1;31610 -1;31952 -1;32010 -1;33696 -1;33787 -1;34232 -1;34337 -1;34483 -1;34555 -1;34617 -1;34667 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-980693) 33554432, degreeTerms% "06916 1;06918 -1;21992 -1;22439 -1;24375 -1;24439 -1;26239 -2;26397 -2;27143 -2;27261 -2;30680 -1;30729 -1;31208 -1;31267 -1;32438 -1;32496 -1;32980 -1;33049 -1;33696 -2;33787 -2;34232 -2;34337 -2;34483 -1;34555 -1;34617 -1;34667 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06918 B08064.0;21992 B08064.95;22439 B08064.72;24375 B08064.86;24439 B08064.73;26239 B08064.93;26397 B08064.74;27143 B08064.87;27261 B08064.75;26239 B08064.96;26397 B08064.76;27143 B08064.88;27261 B08064.77;30680 B08064.94;30729 B08064.78;31208 B08064.89;31267 B08064.79;32438 B08064.17;32496 B08064.18;32980 B08064.19;33049 B08064.20;33696 B08064.21;33787 B08064.22;34232 B08064.23;34337 B08064.24;33696 B08064.25;33787 B08064.26;34232 B08064.27;34337 B08064.28;34483 B08064.29;34555 B08064.30;34617 B08064.31;34667 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06916 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1580335) 67108864, degreeTerms% "06916 1;06917 -1;25096 -1;25281 -1;25468 -1;25558 -1;28740 -2;28884 -2;29447 -2;29616 -2;31562 -1;31610 -1;31952 -1;32010 -1;32438 -1;32496 -1;32980 -1;33049 -1;33696 -2;33787 -2;34232 -2;34337 -2;34483 -1;34555 -1;34617 -1;34667 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06917 B08064.0;25096 B08064.1;25281 B08064.2;25468 B08064.3;25558 B08064.4;28740 B08064.5;28884 B08064.6;29447 B08064.7;29616 B08064.8;28740 B08064.9;28884 B08064.10;29447 B08064.11;29616 B08064.12;31562 B08064.13;31610 B08064.14;31952 B08064.15;32010 B08064.16;32438 B08064.17;32496 B08064.18;32980 B08064.19;33049 B08064.20;33696 B08064.21;33787 B08064.22;34232 B08064.23;34337 B08064.24;33696 B08064.25;33787 B08064.26;34232 B08064.27;34337 B08064.28;34483 B08064.29;34555 B08064.30;34617 B08064.31;34667 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1395733) 33554432, degreeTerms% "03432 1;03436 -1;06928 -1;08189 -1;10843 -1;11671 -1;10864 -1;11716 -1;14221 -1;14451 -1;13182 -1;14576 -1;14980 -1;15329 -1;15008 -1;15380 -1;15620 -1;15771 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03436 B08064.33;06928 B08064.49;08189 B08064.34;10843 B08064.97;11671 B08064.36;10864 B08064.98;11716 B08064.38;14221 B08064.52;14451 B08064.40;13182 B08064.53;14576 B08064.99;14980 B08064.100;15329 B08064.44;15008 B08064.101;15380 B08064.102;15620 B08064.56;15771 B08064.48"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-9555) 67108864, degreeTerms% "03432 1;03441 -1;06901 -1;08189 -1;10791 -1;11671 -1;10823 -1;11716 -1;14148 -1;14451 -1;13257 -1;14576 -1;14938 -1;15329 -1;15031 -1;15380 -1;15601 -1;15771 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03441 B08064.33;06901 B08064.0;08189 B08064.34;10791 B08064.35;11671 B08064.36;10823 B08064.103;11716 B08064.38;14148 B08064.39;14451 B08064.40;13257 B08064.41;14576 B08064.99;14938 B08064.43;15329 B08064.44;15031 B08064.104;15380 B08064.102;15601 B08064.47;15771 B08064.48"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-540579) 67108864, degreeTerms% "03432 1;03435 -1;08967 -1;10843 -1;10791 -1;11671 -1;13441 -1;14221 -1;14148 -1;14451 -1;13863 -1;14980 -1;14938 -1;15329 -1;15479 -1;15620 -1;15601 -1;15771 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03435 B08064.33;08967 B08064.58;10791 B08064.35;10843 B08064.97;11671 B08064.36;13441 B08064.59;14148 B08064.39;14221 B08064.52;14451 B08064.40;13863 B08064.60;14938 B08064.43;14980 B08064.100;15329 B08064.44;15479 B08064.61;15601 B08064.47;15620 B08064.56;15771 B08064.48"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-118783) 67108864, degreeTerms% "03432 1;03434 -1;09072 -1;10864 -1;10823 -1;11716 -1;13441 -1;14221 -1;14148 -1;14451 -1;14003 -1;15008 -1;15031 -1;15380 -1;15479 -1;15620 -1;15601 -1;15771 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03434 B08064.33;09072 B08064.105;10823 B08064.103;10864 B08064.98;11716 B08064.38;13441 B08064.59;14148 B08064.39;14221 B08064.52;14451 B08064.40;14003 B08064.106;15031 B08064.104;15008 B08064.101;15380 B08064.102;15479 B08064.61;15601 B08064.47;15620 B08064.56;15771 B08064.48"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03432 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1480899) 16777216, degreeTerms% "03432 1;03433 -1;12054 -1;13182 -1;13257 -1;14576 -1;13863 -1;14980 -1;14938 -1;15329 -1;14003 -1;15008 -1;15031 -1;15380 -1;15479 -1;15620 -1;15601 -1;15771 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03433 B08064.33;12054 B08064.107;13257 B08064.41;13182 B08064.53;14576 B08064.99;13863 B08064.60;14938 B08064.43;14980 B08064.100;15329 B08064.44;14003 B08064.106;15031 B08064.104;15008 B08064.101;15380 B08064.102;15479 B08064.61;15601 B08064.47;15620 B08064.56;15771 B08064.48"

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-362433) 16777216, degreeTerms% "06922 1;06928 -1;16658 -1;17436 -1;18811 -1;19873 -1;18814 -1;19874 -1;23147 -1;23466 -1;22442 -1;24441 -1;26398 -1;27262 -1;26402 -1;27265 -1;30730 -1;31269 -1;25295 -1;25566 -1;28892 -1;29626 -1;28893 -1;29627 -1;31613 -1;32014 -1;32499 -1;33053 -1;33791 -1;34342 -1;33792 -1;34343 -1;34559 -1;34670 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06928 B08064.0;16658 B08064.64;17436 B08064.65;18811 B08064.66;19873 B08064.67;18814 B08064.68;19874 B08064.69;23147 B08064.70;23466 B08064.71;22442 B08064.72;24441 B08064.73;26398 B08064.74;27262 B08064.75;26402 B08064.76;27265 B08064.77;30730 B08064.78;31269 B08064.79;25295 B08064.2;25566 B08064.4;28892 B08064.6;29626 B08064.8;28893 B08064.10;29627 B08064.12;31613 B08064.80;32014 B08064.81;32499 B08064.18;33053 B08064.20;33791 B08064.22;34342 B08064.24;33792 B08064.26;34343 B08064.28;34559 B08064.30;34670 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1167561) 67108864, degreeTerms% "06922 1;06927 -1;17265 -1;17436 -1;19692 -1;19873 -1;19693 -1;19874 -1;23392 -1;23466 -1;24377 -1;24441 -1;27144 -1;27262 -1;27147 -1;27265 -1;31210 -1;31269 -1;25464 -1;25566 -1;29457 -1;29626 -1;29458 -1;29627 -1;31961 -1;32014 -1;32984 -1;33053 -1;34237 -1;34342 -1;34238 -1;34343 -1;34620 -1;34670 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06927 B08064.0;17265 B08064.108;17436 B08064.65;19692 B08064.83;19873 B08064.67;19693 B08064.84;19874 B08064.69;23392 B08064.85;23466 B08064.71;24377 B08064.86;24441 B08064.73;27144 B08064.87;27262 B08064.75;27147 B08064.88;27265 B08064.77;31210 B08064.89;31269 B08064.79;25464 B08064.109;25566 B08064.4;29457 B08064.7;29626 B08064.8;29458 B08064.11;29627 B08064.12;31961 B08064.15;32014 B08064.81;32984 B08064.19;33053 B08064.20;34237 B08064.23;34342 B08064.24;34238 B08064.27;34343 B08064.28;34620 B08064.31;34670 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-667809) 33554432, degreeTerms% "06922 1;06926 -1;18586 -1;18811 -1;19692 -1;19873 -1;22863 -1;23147 -1;23392 -1;23466 -1;26240 -1;26398 -1;27144 -1;27262 -1;30681 -1;30730 -1;31210 -1;31269 -1;28748 -1;28892 -1;29457 -1;29626 -1;31569 -1;31613 -1;31961 -1;32014 -1;33700 -1;33791 -1;34237 -1;34342 -1;34487 -1;34559 -1;34620 -1;34670 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06926 B08064.0;18586 B08064.91;18811 B08064.66;19692 B08064.83;19873 B08064.67;22863 B08064.92;23147 B08064.70;23392 B08064.85;23466 B08064.71;26240 B08064.93;26398 B08064.74;27144 B08064.87;27262 B08064.75;30681 B08064.94;30730 B08064.78;31210 B08064.89;31269 B08064.79;28748 B08064.5;28892 B08064.6;29457 B08064.7;29626 B08064.8;31569 B08064.13;31613 B08064.80;31961 B08064.15;32014 B08064.81;33700 B08064.21;33791 B08064.22;34237 B08064.23;34342 B08064.24;34487 B08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-967757) 67108864, degreeTerms% "06922 1;06925 -1;18589 -1;18814 -1;19693 -1;19874 -1;22863 -1;23147 -1;23392 -1;23466 -1;26244 -1;26402 -1;27147 -1;27265 -1;30681 -1;30730 -1;31210 -1;31269 -1;28749 -1;28893 -1;29458 -1;29627 -1;31569 -1;31613 -1;31961 -1;32014 -1;33701 -1;33792 -1;34238 -1;34343 -1;34487 -1;34559 -1;34620 -1;34670 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06925 B08064.0;18589 B08064.110;18814 B08064.68;19693 B08064.84;19874 B08064.69;22863 B08064.92;23147 B08064.70;23392 B08064.85;23466 B08064.71;26244 B08064.96;26402 B08064.76;27147 B08064.88;27265 B08064.77;30681 B08064.94;30730 B08064.78;31210 B08064.89;31269 B08064.79;28749 B08064.9;28893 B08064.10;29458 B08064.11;29627 B08064.12;31569 B08064.13;31613 B08064.80;31961 B08064.15;32014 B08064.81;33701 B08064.25;33792 B08064.26;34238 B08064.27;34343 B08064.28;34487 B08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1050659) 67108864, degreeTerms% "06922 1;06924 -1;21995 -1;22442 -1;24377 -1;24441 -1;26240 -1;26398 -1;27144 -1;27262 -1;26244 -1;26402 -1;27147 -1;27265 -1;30681 -1;30730 -1;31210 -1;31269 -1;32441 -1;32499 -1;32984 -1;33053 -1;33700 -1;33791 -1;34237 -1;34342 -1;33701 -1;33792 -1;34238 -1;34343 -1;34487 -1;34559 -1;34620 -1;34670 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06924 B08064.0;21995 B08064.95;22442 B08064.72;24377 B08064.86;24441 B08064.73;26240 B08064.93;26398 B08064.74;27144 B08064.87;27262 B08064.75;26244 B08064.96;26402 B08064.76;27147 B08064.88;27265 B08064.77;30681 B08064.94;30730 B08064.78;31210 B08064.89;31269 B08064.79;32441 B08064.17;32499 B08064.18;32984 B08064.19;33053 B08064.20;33700 B08064.21;33791 B08064.22;34237 B08064.23;34342 B08064.24;33701 B08064.25;33792 B08064.26;34238 B08064.27;34343 B08064.28;34487 B08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06922 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-567537) 33554432, degreeTerms% "06922 1;06923 -1;25110 -1;25295 -1;25464 -1;25566 -1;28748 -1;28892 -1;29457 -1;29626 -1;28749 -1;28893 -1;29458 -1;29627 -1;31569 -1;31613 -1;31961 -1;32014 -1;32441 -1;32499 -1;32984 -1;33053 -1;33700 -1;33791 -1;34237 -1;34342 -1;33701 -1;33792 -1;34238 -1;34343 -1;34487 -1;34559 -1;34620 -1;34670 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06923 B08064.0;25110 B08064.1;25295 B08064.2;25464 B08064.109;25566 B08064.4;28748 B08064.5;28892 B08064.6;29457 B08064.7;29626 B08064.8;28749 B08064.9;28893 B08064.10;29458 B08064.11;29627 B08064.12;31569 B08064.13;31613 B08064.80;31961 B08064.15;32014 B08064.81;32441 B08064.17;32499 B08064.18;32984 B08064.19;33053 B08064.20;33700 B08064.21;33791 B08064.22;34237 B08064.23;34342 B08064.24;33701 B08064.25;33792 B08064.26;34238 B08064.27;34343 B08064.28;34487 B08064.29;34559 B08064.30;34620 B08064.31;34670 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-269551) 16777216, degreeTerms% "03487 1;03490 -1;06934 -1;08212 -1;10871 -2;11742 -2;14227 -1;14474 -1;13169 -1;14572 -1;15001 -2;15376 -2;15626 -1;15788 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03490 B08064.33;06934 B08064.49;08212 B08064.34;10871 B08064.97;11742 B08064.36;10871 B08064.98;11742 B08064.38;14227 B08064.52;14474 B08064.40;13169 B08064.53;14572 B08064.42;15001 B08064.100;15376 B08064.44;15001 B08064.101;15376 B08064.46;15626 B08064.56;15788 B08064.48"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-64449) 4194304, degreeTerms% "03487 1;03491 -1;06933 -1;08212 -1;10869 -2;11742 -2;14226 -1;14474 -1;13167 -1;14572 -1;14999 -2;15376 -2;15625 -1;15788 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03491 B08064.33;06933 B08064.0;08212 B08064.34;10869 B08064.35;11742 B08064.36;10869 B08064.37;11742 B08064.38;14226 B08064.39;14474 B08064.40;13167 B08064.41;14572 B08064.42;14999 B08064.43;15376 B08064.44;14999 B08064.45;15376 B08064.46;15625 B08064.47;15788 B08064.48"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-146461) 33554432, degreeTerms% "03487 1;03489 -1;09086 -1;10871 -1;10869 -1;11742 -1;13453 -1;14227 -1;14226 -1;14474 -1;13975 -1;15001 -1;14999 -1;15376 -1;15495 -1;15626 -1;15625 -1;15788 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03489 B08064.57;09086 B08064.58;10869 B08064.35;10871 B08064.97;11742 B08064.36;13453 B08064.59;14226 B08064.39;14227 B08064.52;14474 B08064.40;13975 B08064.60;14999 B08064.43;15001 B08064.100;15376 B08064.44;15495 B08064.61;15625 B08064.47;15626 B08064.56;15788 B08064.48"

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

end EN.Certificate.ReplayDegreeRows.Rows08080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-146461) 33554432, degreeTerms% "03487 1;03489 -1;09086 -1;10871 -1;10869 -1;11742 -1;13453 -1;14227 -1;14226 -1;14474 -1;13975 -1;15001 -1;14999 -1;15376 -1;15495 -1;15626 -1;15625 -1;15788 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03489 B08064.57;09086 B08064.58;10869 B08064.35;10871 B08064.97;11742 B08064.36;13453 B08064.59;14226 B08064.39;14227 B08064.52;14474 B08064.40;13975 B08064.60;14999 B08064.43;15001 B08064.100;15376 B08064.44;15495 B08064.61;15625 B08064.47;15626 B08064.56;15788 B08064.48"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03487 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-310099) 33554432, degreeTerms% "03487 1;03488 -1;12028 -1;13169 -1;13167 -1;14572 -1;13975 -2;15001 -2;14999 -2;15376 -2;15495 -1;15626 -1;15625 -1;15788 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03488 B08064.33;12028 B08064.62;13167 B08064.41;13169 B08064.53;14572 B08064.42;13975 B08064.60;14999 B08064.43;15001 B08064.100;15376 B08064.44;13975 B08064.63;14999 B08064.45;15001 B08064.101;15376 B08064.46;15495 B08064.61;15625 B08064.47;15626 B08064.56;15788 B08064.48"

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1279557) 67108864, degreeTerms% "06929 1;06934 -1;16659 -1;17437 -1;18815 -2;19875 -2;23148 -1;23467 -1;22440 -1;24440 -1;26401 -2;27264 -2;30731 -1;31270 -1;25296 -1;25567 -1;28894 -2;29628 -2;31614 -1;32015 -1;32500 -1;33054 -1;33793 -2;34344 -2;34560 -1;34671 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06934 B08064.0;16659 B08064.64;17437 B08064.65;18815 B08064.66;19875 B08064.67;18815 B08064.68;19875 B08064.69;23148 B08064.70;23467 B08064.71;22440 B08064.72;24440 B08064.73;26401 B08064.74;27264 B08064.75;26401 B08064.76;27264 B08064.77;30731 B08064.78;31270 B08064.79;25296 B08064.2;25567 B08064.4;28894 B08064.6;29628 B08064.8;28894 B08064.10;29628 B08064.12;31614 B08064.80;32015 B08064.81;32500 B08064.18;33054 B08064.20;33793 B08064.22;34344 B08064.24;33793 B08064.26;34344 B08064.28;34560 B08064.30;34671 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1979421) 67108864, degreeTerms% "06929 1;06933 -1;17270 -1;17437 -1;19695 -2;19875 -2;23394 -1;23467 -1;24376 -1;24440 -1;27146 -2;27264 -2;31211 -1;31270 -1;25474 -1;25567 -1;29459 -2;29628 -2;31962 -1;32015 -1;32985 -1;33054 -1;34239 -2;34344 -2;34621 -1;34671 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06933 B08064.0;17270 B08064.82;17437 B08064.65;19695 B08064.83;19875 B08064.67;19695 B08064.84;19875 B08064.69;23394 B08064.85;23467 B08064.71;24376 B08064.86;24440 B08064.73;27146 B08064.87;27264 B08064.75;27146 B08064.88;27264 B08064.77;31211 B08064.89;31270 B08064.79;25474 B08064.3;25567 B08064.4;29459 B08064.7;29628 B08064.8;29459 B08064.11;29628 B08064.12;31962 B08064.15;32015 B08064.81;32985 B08064.19;33054 B08064.20;34239 B08064.23;34344 B08064.24;34239 B08064.27;34344 B08064.28;34621 B08064.31;34671 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-586435) 33554432, degreeTerms% "06929 1;06932 -1;18590 -1;18815 -1;19695 -1;19875 -1;22864 -1;23148 -1;23394 -1;23467 -1;26243 -1;26401 -1;27146 -1;27264 -1;30682 -1;30731 -1;31211 -1;31270 -1;28750 -1;28894 -1;29459 -1;29628 -1;31570 -1;31614 -1;31962 -1;32015 -1;33702 -1;33793 -1;34239 -1;34344 -1;34488 -1;34560 -1;34621 -1;34671 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06932 B08064.90;18590 B08064.91;18815 B08064.66;19695 B08064.83;19875 B08064.67;22864 B08064.92;23148 B08064.70;23394 B08064.85;23467 B08064.71;26243 B08064.93;26401 B08064.74;27146 B08064.87;27264 B08064.75;30682 B08064.94;30731 B08064.78;31211 B08064.89;31270 B08064.79;28750 B08064.5;28894 B08064.6;29459 B08064.7;29628 B08064.8;31570 B08064.13;31614 B08064.80;31962 B08064.15;32015 B08064.81;33702 B08064.21;33793 B08064.22;34239 B08064.23;34344 B08064.24;34488 B08064.29;34560 B08064.30;34621 B08064.31;34671 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-586435) 33554432, degreeTerms% "06929 1;06932 -1;18590 -1;18815 -1;19695 -1;19875 -1;22864 -1;23148 -1;23394 -1;23467 -1;26243 -1;26401 -1;27146 -1;27264 -1;30682 -1;30731 -1;31211 -1;31270 -1;28750 -1;28894 -1;29459 -1;29628 -1;31570 -1;31614 -1;31962 -1;32015 -1;33702 -1;33793 -1;34239 -1;34344 -1;34488 -1;34560 -1;34621 -1;34671 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-673687) 67108864, degreeTerms% "06929 1;06931 -1;21993 -1;22440 -1;24376 -1;24440 -1;26243 -2;26401 -2;27146 -2;27264 -2;30682 -1;30731 -1;31211 -1;31270 -1;32442 -1;32500 -1;32985 -1;33054 -1;33702 -2;33793 -2;34239 -2;34344 -2;34488 -1;34560 -1;34621 -1;34671 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06931 B08064.0;21993 B08064.95;22440 B08064.72;24376 B08064.86;24440 B08064.73;26243 B08064.93;26401 B08064.74;27146 B08064.87;27264 B08064.75;26243 B08064.96;26401 B08064.76;27146 B08064.88;27264 B08064.77;30682 B08064.94;30731 B08064.78;31211 B08064.89;31270 B08064.79;32442 B08064.17;32500 B08064.18;32985 B08064.19;33054 B08064.20;33702 B08064.21;33793 B08064.22;34239 B08064.23;34344 B08064.24;33702 B08064.25;33793 B08064.26;34239 B08064.27;34344 B08064.28;34488 B08064.29;34560 B08064.30;34621 B08064.31;34671 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06929 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1014513) 67108864, degreeTerms% "06929 1;06930 -1;25111 -1;25296 -1;25474 -1;25567 -1;28750 -2;28894 -2;29459 -2;29628 -2;31570 -1;31614 -1;31962 -1;32015 -1;32442 -1;32500 -1;32985 -1;33054 -1;33702 -2;33793 -2;34239 -2;34344 -2;34488 -1;34560 -1;34621 -1;34671 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06930 B08064.0;25111 B08064.1;25296 B08064.2;25474 B08064.3;25567 B08064.4;28750 B08064.5;28894 B08064.6;29459 B08064.7;29628 B08064.8;28750 B08064.9;28894 B08064.10;29459 B08064.11;29628 B08064.12;31570 B08064.13;31614 B08064.80;31962 B08064.15;32015 B08064.81;32442 B08064.17;32500 B08064.18;32985 B08064.19;33054 B08064.20;33702 B08064.21;33793 B08064.22;34239 B08064.23;34344 B08064.24;33702 B08064.25;33793 B08064.26;34239 B08064.27;34344 B08064.28;34488 B08064.29;34560 B08064.30;34621 B08064.31;34671 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-345825) 8388608, degreeTerms% "03503 1;03507 -1;06940 -1;08222 -1;10850 -2;11749 -2;14233 -1;14480 -1;13188 -1;14592 -1;14994 -2;15394 -2;15631 -1;15793 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03507 B08064.33;06940 B08064.0;08222 B08064.34;10850 B08064.35;11749 B08064.36;10850 B08064.37;11749 B08064.38;14233 B08064.39;14480 B08064.40;13188 B08064.41;14592 B08064.42;14994 B08064.43;15394 B08064.44;14994 B08064.45;15394 B08064.46;15631 B08064.47;15793 B08064.48"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-805159) 67108864, degreeTerms% "03503 1;03506 -1;07003 -1;08222 -1;10914 -2;11749 -2;14292 -1;14480 -1;13341 -1;14592 -1;15093 -2;15394 -2;15692 -1;15793 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03506 B08064.33;07003 B08064.49;08222 B08064.34;10914 B08064.97;11749 B08064.36;10914 B08064.98;11749 B08064.38;14292 B08064.52;14480 B08064.40;13341 B08064.53;14592 B08064.42;15093 B08064.54;15394 B08064.44;15093 B08064.55;15394 B08064.46;15692 B08064.56;15793 B08064.48"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-144709) 8388608, degreeTerms% "03503 1;03505 -1;09000 -1;10850 -1;10914 -1;11749 -1;13414 -1;14233 -1;14292 -1;14480 -1;13911 -1;14994 -1;15093 -1;15394 -1;15443 -1;15631 -1;15692 -1;15793 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03505 B08064.57;09000 B08064.58;10850 B08064.35;10914 B08064.97;11749 B08064.36;13414 B08064.111;14233 B08064.39;14292 B08064.52;14480 B08064.40;13911 B08064.60;14994 B08064.43;15093 B08064.54;15394 B08064.44;15443 B08064.112;15631 B08064.47;15692 B08064.56;15793 B08064.48"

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-144709) 8388608, degreeTerms% "03503 1;03505 -1;09000 -1;10850 -1;10914 -1;11749 -1;13414 -1;14233 -1;14292 -1;14480 -1;13911 -1;14994 -1;15093 -1;15394 -1;15443 -1;15631 -1;15692 -1;15793 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03503 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4066941) 67108864, degreeTerms% "03503 1;03504 -1;12060 -1;13188 -1;13341 -1;14592 -1;13911 -2;14994 -2;15093 -2;15394 -2;15443 -1;15631 -1;15692 -1;15793 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03504 B08064.33;12060 B08064.62;13188 B08064.41;13341 B08064.53;14592 B08064.42;13911 B08064.60;14994 B08064.43;15093 B08064.54;15394 B08064.44;13911 B08064.63;14994 B08064.45;15093 B08064.55;15394 B08064.46;15443 B08064.112;15631 B08064.47;15692 B08064.56;15793 B08064.48"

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (6405) 8388608, degreeTerms% "06935 1;06940 -1;16660 -1;17439 -1;18812 -2;19876 -2;23149 -1;23468 -1;22443 -1;24444 -1;26400 -2;27267 -2;30732 -1;31271 -1;25298 -1;25569 -1;28897 -2;29631 -2;31615 -1;32016 -1;32501 -1;33055 -1;33794 -2;34345 -2;34561 -1;34672 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06940 B08064.0;16660 B08064.64;17439 B08064.65;18812 B08064.66;19876 B08064.67;18812 B08064.68;19876 B08064.69;23149 B08064.70;23468 B08064.71;22443 B08064.72;24444 B08064.73;26400 B08064.74;27267 B08064.75;26400 B08064.76;27267 B08064.77;30732 B08064.78;31271 B08064.79;25298 B08064.2;25569 B08064.4;28897 B08064.6;29631 B08064.8;28897 B08064.10;29631 B08064.12;31615 B08064.80;32016 B08064.81;32501 B08064.18;33055 B08064.20;33794 B08064.22;34345 B08064.24;33794 B08064.26;34345 B08064.28;34561 B08064.30;34672 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-10021) 1048576, degreeTerms% "06935 1;06939 -1;17272 -1;17439 -1;19696 -2;19876 -2;23395 -1;23468 -1;24380 -1;24444 -1;27149 -2;27267 -2;31214 -1;31271 -1;25476 -1;25569 -1;29462 -2;29631 -2;31965 -1;32016 -1;32986 -1;33055 -1;34240 -2;34345 -2;34622 -1;34672 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06939 B08064.0;17272 B08064.82;17439 B08064.65;19696 B08064.83;19876 B08064.67;19696 B08064.84;19876 B08064.69;23395 B08064.85;23468 B08064.71;24380 B08064.86;24444 B08064.73;27149 B08064.87;27267 B08064.75;27149 B08064.88;27267 B08064.77;31214 B08064.89;31271 B08064.79;25476 B08064.3;25569 B08064.4;29462 B08064.7;29631 B08064.8;29462 B08064.11;29631 B08064.12;31965 B08064.15;32016 B08064.81;32986 B08064.19;33055 B08064.20;34240 B08064.23;34345 B08064.24;34240 B08064.27;34345 B08064.28;34622 B08064.31;34672 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-418711) 33554432, degreeTerms% "06935 1;06938 -1;18587 -1;18812 -1;19696 -1;19876 -1;22865 -1;23149 -1;23395 -1;23468 -1;26242 -1;26400 -1;27149 -1;27267 -1;30685 -1;30732 -1;31214 -1;31271 -1;28753 -1;28897 -1;29462 -1;29631 -1;31573 -1;31615 -1;31965 -1;32016 -1;33703 -1;33794 -1;34240 -1;34345 -1;34489 -1;34561 -1;34622 -1;34672 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06938 B08064.90;18587 B08064.91;18812 B08064.66;19696 B08064.83;19876 B08064.67;22865 B08064.92;23149 B08064.70;23395 B08064.85;23468 B08064.71;26242 B08064.93;26400 B08064.74;27149 B08064.87;27267 B08064.75;30685 B08064.94;30732 B08064.78;31214 B08064.89;31271 B08064.79;28753 B08064.5;28897 B08064.6;29462 B08064.7;29631 B08064.8;31573 B08064.13;31615 B08064.80;31965 B08064.15;32016 B08064.81;33703 B08064.21;33794 B08064.22;34240 B08064.23;34345 B08064.24;34489 B08064.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-418711) 33554432, degreeTerms% "06935 1;06938 -1;18587 -1;18812 -1;19696 -1;19876 -1;22865 -1;23149 -1;23395 -1;23468 -1;26242 -1;26400 -1;27149 -1;27267 -1;30685 -1;30732 -1;31214 -1;31271 -1;28753 -1;28897 -1;29462 -1;29631 -1;31573 -1;31615 -1;31965 -1;32016 -1;33703 -1;33794 -1;34240 -1;34345 -1;34489 -1;34561 -1;34622 -1;34672 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06938 B08064.90;18587 B08064.91;18812 B08064.66;19696 B08064.83;19876 B08064.67;22865 B08064.92;23149 B08064.70;23395 B08064.85;23468 B08064.71;26242 B08064.93;26400 B08064.74;27149 B08064.87;27267 B08064.75;30685 B08064.94;30732 B08064.78;31214 B08064.89;31271 B08064.79;28753 B08064.5;28897 B08064.6;29462 B08064.7;29631 B08064.8;31573 B08064.13;31615 B08064.80;31965 B08064.15;32016 B08064.81;33703 B08064.21;33794 B08064.22;34240 B08064.23;34345 B08064.24;34489 B08064.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (32783) 16777216, degreeTerms% "06935 1;06937 -1;21996 -1;22443 -1;24380 -1;24444 -1;26242 -2;26400 -2;27149 -2;27267 -2;30685 -1;30732 -1;31214 -1;31271 -1;32443 -1;32501 -1;32986 -1;33055 -1;33703 -2;33794 -2;34240 -2;34345 -2;34489 -1;34561 -1;34622 -1;34672 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06937 B08064.0;21996 B08064.95;22443 B08064.72;24380 B08064.86;24444 B08064.73;26242 B08064.93;26400 B08064.74;27149 B08064.87;27267 B08064.75;26242 B08064.96;26400 B08064.76;27149 B08064.88;27267 B08064.77;30685 B08064.94;30732 B08064.78;31214 B08064.89;31271 B08064.79;32443 B08064.17;32501 B08064.18;32986 B08064.19;33055 B08064.20;33703 B08064.21;33794 B08064.22;34240 B08064.23;34345 B08064.24;33703 B08064.25;33794 B08064.26;34240 B08064.27;34345 B08064.28;34489 B08064.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06935 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2191) 8388608, degreeTerms% "06935 1;06936 -1;25113 -1;25298 -1;25476 -1;25569 -1;28753 -2;28897 -2;29462 -2;29631 -2;31573 -1;31615 -1;31965 -1;32016 -1;32443 -1;32501 -1;32986 -1;33055 -1;33703 -2;33794 -2;34240 -2;34345 -2;34489 -1;34561 -1;34622 -1;34672 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06936 B08064.0;25113 B08064.1;25298 B08064.2;25476 B08064.3;25569 B08064.4;28753 B08064.5;28897 B08064.6;29462 B08064.7;29631 B08064.8;28753 B08064.9;28897 B08064.10;29462 B08064.11;29631 B08064.12;31573 B08064.13;31615 B08064.80;31965 B08064.15;32016 B08064.81;32443 B08064.17;32501 B08064.18;32986 B08064.19;33055 B08064.20;33703 B08064.21;33794 B08064.22;34240 B08064.23;34345 B08064.24;33703 B08064.25;33794 B08064.26;34240 B08064.27;34345 B08064.28;34489 B08064.29;34561 B08064.30;34622 B08064.31;34672 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-808129) 33554432, degreeTerms% "06941 1;06946 -1;16661 -1;17440 -1;18816 -2;19877 -2;23151 -1;23469 -1;22467 -1;24445 -1;26410 -2;27269 -2;30733 -1;31272 -1;25278 -1;25557 -1;28883 -2;29615 -2;31609 -1;32009 -1;32502 -1;33056 -1;33795 -2;34346 -2;34562 -1;34673 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06946 B08064.0;16661 B08064.64;17440 B08064.65;18816 B08064.113;19877 B08064.67;18816 B08064.114;19877 B08064.69;23151 B08064.70;23469 B08064.71;22467 B08064.72;24445 B08064.73;26410 B08064.115;27269 B08064.75;26410 B08064.116;27269 B08064.77;30733 B08064.78;31272 B08064.79;25278 B08064.2;25557 B08064.4;28883 B08064.6;29615 B08064.8;28883 B08064.10;29615 B08064.12;31609 B08064.14;32009 B08064.16;32502 B08064.18;33056 B08064.20;33795 B08064.22;34346 B08064.24;33795 B08064.26;34346 B08064.28;34562 B08064.30;34673 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-826587) 33554432, degreeTerms% "06941 1;06945 -1;17273 -1;17440 -1;19698 -2;19877 -2;23397 -1;23469 -1;24390 -1;24445 -1;27160 -2;27269 -2;31215 -1;31272 -1;25467 -1;25557 -1;29446 -2;29615 -2;31951 -1;32009 -1;32987 -1;33056 -1;34241 -2;34346 -2;34623 -1;34673 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06945 B08064.0;17273 B08064.82;17440 B08064.65;19698 B08064.83;19877 B08064.67;19698 B08064.84;19877 B08064.69;23397 B08064.85;23469 B08064.71;24390 B08064.86;24445 B08064.73;27160 B08064.87;27269 B08064.75;27160 B08064.88;27269 B08064.77;31215 B08064.89;31272 B08064.79;25467 B08064.3;25557 B08064.4;29446 B08064.7;29615 B08064.8;29446 B08064.11;29615 B08064.12;31951 B08064.15;32009 B08064.16;32987 B08064.19;33056 B08064.20;34241 B08064.23;34346 B08064.24;34241 B08064.27;34346 B08064.28;34623 B08064.31;34673 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1549983) 67108864, degreeTerms% "06941 1;06944 -1;18591 -1;18816 -1;19698 -1;19877 -1;22867 -1;23151 -1;23397 -1;23469 -1;26254 -1;26410 -1;27160 -1;27269 -1;30686 -1;30733 -1;31215 -1;31272 -1;28739 -1;28883 -1;29446 -1;29615 -1;31561 -1;31609 -1;31951 -1;32009 -1;33704 -1;33795 -1;34241 -1;34346 -1;34490 -1;34562 -1;34623 -1;34673 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06944 B08064.90;18591 B08064.91;18816 B08064.113;19698 B08064.83;19877 B08064.67;22867 B08064.92;23151 B08064.70;23397 B08064.85;23469 B08064.71;26254 B08064.93;26410 B08064.115;27160 B08064.87;27269 B08064.75;30686 B08064.94;30733 B08064.78;31215 B08064.89;31272 B08064.79;28739 B08064.5;28883 B08064.6;29446 B08064.7;29615 B08064.8;31561 B08064.13;31609 B08064.14;31951 B08064.15;32009 B08064.16;33704 B08064.21;33795 B08064.22;34241 B08064.23;34346 B08064.24;34490 B08064.29;34562 B08064.30;34623 B08064.31;34673 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1549983) 67108864, degreeTerms% "06941 1;06944 -1;18591 -1;18816 -1;19698 -1;19877 -1;22867 -1;23151 -1;23397 -1;23469 -1;26254 -1;26410 -1;27160 -1;27269 -1;30686 -1;30733 -1;31215 -1;31272 -1;28739 -1;28883 -1;29446 -1;29615 -1;31561 -1;31609 -1;31951 -1;32009 -1;33704 -1;33795 -1;34241 -1;34346 -1;34490 -1;34562 -1;34623 -1;34673 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1188787) 67108864, degreeTerms% "06941 1;06943 -1;22012 -1;22467 -1;24390 -1;24445 -1;26254 -2;26410 -2;27160 -2;27269 -2;30686 -1;30733 -1;31215 -1;31272 -1;32444 -1;32502 -1;32987 -1;33056 -1;33704 -2;33795 -2;34241 -2;34346 -2;34490 -1;34562 -1;34623 -1;34673 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06943 B08064.0;22012 B08064.95;22467 B08064.72;24390 B08064.86;24445 B08064.73;26254 B08064.93;26410 B08064.115;27160 B08064.87;27269 B08064.75;26254 B08064.96;26410 B08064.116;27160 B08064.88;27269 B08064.77;30686 B08064.94;30733 B08064.78;31215 B08064.89;31272 B08064.79;32444 B08064.17;32502 B08064.18;32987 B08064.19;33056 B08064.20;33704 B08064.21;33795 B08064.22;34241 B08064.23;34346 B08064.24;33704 B08064.25;33795 B08064.26;34241 B08064.27;34346 B08064.28;34490 B08064.29;34562 B08064.30;34623 B08064.31;34673 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06941 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-786367) 33554432, degreeTerms% "06941 1;06942 -1;25094 -1;25278 -1;25467 -1;25557 -1;28739 -2;28883 -2;29446 -2;29615 -2;31561 -1;31609 -1;31951 -1;32009 -1;32444 -1;32502 -1;32987 -1;33056 -1;33704 -2;33795 -2;34241 -2;34346 -2;34490 -1;34562 -1;34623 -1;34673 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06942 B08064.0;25094 B08064.1;25278 B08064.2;25467 B08064.3;25557 B08064.4;28739 B08064.5;28883 B08064.6;29446 B08064.7;29615 B08064.8;28739 B08064.9;28883 B08064.10;29446 B08064.11;29615 B08064.12;31561 B08064.13;31609 B08064.14;31951 B08064.15;32009 B08064.16;32444 B08064.17;32502 B08064.18;32987 B08064.19;33056 B08064.20;33704 B08064.21;33795 B08064.22;34241 B08064.23;34346 B08064.24;33704 B08064.25;33795 B08064.26;34241 B08064.27;34346 B08064.28;34490 B08064.29;34562 B08064.30;34623 B08064.31;34673 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (450749) 67108864, degreeTerms% "06947 1;06953 -1;16663 -1;17441 -1;18817 -1;19878 -1;18818 -1;19879 -1;23152 -1;23470 -1;22470 -1;24446 -1;26411 -1;27270 -1;26413 -1;27271 -1;30734 -1;31274 -1;25282 -1;25560 -1;28885 -1;29618 -1;28886 -1;29619 -1;31611 -1;32012 -1;32505 -1;33060 -1;33799 -1;34351 -1;33800 -1;34352 -1;34566 -1;34675 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06953 B08064.0;16663 B08064.64;17441 B08064.65;18817 B08064.113;19878 B08064.67;18818 B08064.114;19879 B08064.69;23152 B08064.70;23470 B08064.71;22470 B08064.72;24446 B08064.117;26411 B08064.115;27270 B08064.75;26413 B08064.116;27271 B08064.118;30734 B08064.78;31274 B08064.79;25282 B08064.2;25560 B08064.4;28885 B08064.6;29618 B08064.8;28886 B08064.10;29619 B08064.12;31611 B08064.14;32012 B08064.16;32505 B08064.18;33060 B08064.20;33799 B08064.22;34351 B08064.24;33800 B08064.26;34352 B08064.28;34566 B08064.30;34675 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (161727) 33554432, degreeTerms% "06947 1;06952 -1;17266 -1;17441 -1;19699 -1;19878 -1;19700 -1;19879 -1;23398 -1;23470 -1;24392 -1;24446 -1;27161 -1;27270 -1;27164 -1;27271 -1;31217 -1;31274 -1;25461 -1;25560 -1;29449 -1;29618 -1;29450 -1;29619 -1;31954 -1;32012 -1;32991 -1;33060 -1;34246 -1;34351 -1;34247 -1;34352 -1;34625 -1;34675 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06952 B08064.0;17266 B08064.108;17441 B08064.65;19699 B08064.83;19878 B08064.67;19700 B08064.84;19879 B08064.69;23398 B08064.85;23470 B08064.71;24392 B08064.86;24446 B08064.117;27161 B08064.87;27270 B08064.75;27164 B08064.88;27271 B08064.118;31217 B08064.89;31274 B08064.79;25461 B08064.109;25560 B08064.4;29449 B08064.7;29618 B08064.8;29450 B08064.11;29619 B08064.12;31954 B08064.15;32012 B08064.16;32991 B08064.19;33060 B08064.20;34246 B08064.23;34351 B08064.24;34247 B08064.27;34352 B08064.28;34625 B08064.31;34675 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (332265) 33554432, degreeTerms% "06947 1;06951 -1;18592 -1;18817 -1;19699 -1;19878 -1;22868 -1;23152 -1;23398 -1;23470 -1;26255 -1;26411 -1;27161 -1;27270 -1;30687 -1;30734 -1;31217 -1;31274 -1;28741 -1;28885 -1;29449 -1;29618 -1;31563 -1;31611 -1;31954 -1;32012 -1;33708 -1;33799 -1;34246 -1;34351 -1;34494 -1;34566 -1;34625 -1;34675 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06951 B08064.0;18592 B08064.91;18817 B08064.113;19699 B08064.83;19878 B08064.67;22868 B08064.92;23152 B08064.70;23398 B08064.85;23470 B08064.71;26255 B08064.93;26411 B08064.115;27161 B08064.87;27270 B08064.75;30687 B08064.94;30734 B08064.78;31217 B08064.89;31274 B08064.79;28741 B08064.5;28885 B08064.6;29449 B08064.7;29618 B08064.8;31563 B08064.13;31611 B08064.14;31954 B08064.15;32012 B08064.16;33708 B08064.21;33799 B08064.22;34246 B08064.23;34351 B08064.24;34494 B08064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-423971) 67108864, degreeTerms% "06947 1;06950 -1;18595 -1;18818 -1;19700 -1;19879 -1;22868 -1;23152 -1;23398 -1;23470 -1;26259 -1;26413 -1;27164 -1;27271 -1;30687 -1;30734 -1;31217 -1;31274 -1;28742 -1;28886 -1;29450 -1;29619 -1;31563 -1;31611 -1;31954 -1;32012 -1;33709 -1;33800 -1;34247 -1;34352 -1;34494 -1;34566 -1;34625 -1;34675 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06950 B08064.0;18595 B08064.110;18818 B08064.114;19700 B08064.84;19879 B08064.69;22868 B08064.92;23152 B08064.70;23398 B08064.85;23470 B08064.71;26259 B08064.96;26413 B08064.116;27164 B08064.88;27271 B08064.118;30687 B08064.94;30734 B08064.78;31217 B08064.89;31274 B08064.79;28742 B08064.9;28886 B08064.10;29450 B08064.11;29619 B08064.12;31563 B08064.13;31611 B08064.14;31954 B08064.15;32012 B08064.16;33709 B08064.25;33800 B08064.26;34247 B08064.27;34352 B08064.28;34494 B08064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1066233) 67108864, degreeTerms% "06947 1;06949 -1;22015 -1;22470 -1;24392 -1;24446 -1;26255 -1;26411 -1;27161 -1;27270 -1;26259 -1;26413 -1;27164 -1;27271 -1;30687 -1;30734 -1;31217 -1;31274 -1;32447 -1;32505 -1;32991 -1;33060 -1;33708 -1;33799 -1;34246 -1;34351 -1;33709 -1;33800 -1;34247 -1;34352 -1;34494 -1;34566 -1;34625 -1;34675 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06949 B08064.0;22015 B08064.95;22470 B08064.72;24392 B08064.86;24446 B08064.117;26255 B08064.93;26411 B08064.115;27161 B08064.87;27270 B08064.75;26259 B08064.96;26413 B08064.116;27164 B08064.88;27271 B08064.118;30687 B08064.94;30734 B08064.78;31217 B08064.89;31274 B08064.79;32447 B08064.17;32505 B08064.18;32991 B08064.19;33060 B08064.20;33708 B08064.21;33799 B08064.22;34246 B08064.23;34351 B08064.24;33709 B08064.25;33800 B08064.26;34247 B08064.27;34352 B08064.28;34494 B08064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06947 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (864879) 33554432, degreeTerms% "06947 1;06948 -1;25097 -1;25282 -1;25461 -1;25560 -1;28741 -1;28885 -1;29449 -1;29618 -1;28742 -1;28886 -1;29450 -1;29619 -1;31563 -1;31611 -1;31954 -1;32012 -1;32447 -1;32505 -1;32991 -1;33060 -1;33708 -1;33799 -1;34246 -1;34351 -1;33709 -1;33800 -1;34247 -1;34352 -1;34494 -1;34566 -1;34625 -1;34675 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06948 B08064.0;25097 B08064.1;25282 B08064.2;25461 B08064.109;25560 B08064.4;28741 B08064.5;28885 B08064.6;29449 B08064.7;29618 B08064.8;28742 B08064.9;28886 B08064.10;29450 B08064.11;29619 B08064.12;31563 B08064.13;31611 B08064.14;31954 B08064.15;32012 B08064.16;32447 B08064.17;32505 B08064.18;32991 B08064.19;33060 B08064.20;33708 B08064.21;33799 B08064.22;34246 B08064.23;34351 B08064.24;33709 B08064.25;33800 B08064.26;34247 B08064.27;34352 B08064.28;34494 B08064.29;34566 B08064.30;34625 B08064.31;34675 B08064.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-534423) 33554432, degreeTerms% "06954 1;06959 -1;16664 -1;17442 -1;18819 -2;19880 -2;23153 -1;23471 -1;22468 -1;24446 -1;26412 -2;27271 -2;30735 -1;31275 -1;25283 -1;25561 -1;28887 -2;29620 -2;31612 -1;32013 -1;32506 -1;33061 -1;33801 -2;34353 -2;34567 -1;34676 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06959 B08064.0;16664 B08064.64;17442 B08064.65;18819 B08064.113;19880 B08064.67;18819 B08064.114;19880 B08064.69;23153 B08064.70;23471 B08064.71;22468 B08064.72;24446 B08064.73;26412 B08064.115;27271 B08064.75;26412 B08064.116;27271 B08064.77;30735 B08064.78;31275 B08064.79;25283 B08064.2;25561 B08064.4;28887 B08064.6;29620 B08064.8;28887 B08064.10;29620 B08064.12;31612 B08064.14;32013 B08064.16;32506 B08064.18;33061 B08064.20;33801 B08064.22;34353 B08064.24;33801 B08064.26;34353 B08064.28;34567 B08064.30;34676 B08064.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08112
end
