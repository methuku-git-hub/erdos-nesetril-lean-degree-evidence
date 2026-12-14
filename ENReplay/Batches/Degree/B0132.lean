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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08448
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-610131) 67108864, degreeTerms% "01637 1;01647 -1;04303 -1;04431 -1;07668 -1;07971 -1;06558 -1;06948 -1;10553 -1;10846 -1;06572 -1;06955 -1;10560 -1;10853 -1;09285 -1;09450 -1;11589 -1;11744 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01647 B08448.0;04303 B08448.1;04431 B08448.2;06558 B08448.3;06948 B08448.4;06572 B08448.5;06955 B08448.6;09285 B08448.7;09450 B08448.8;07668 B08448.9;07971 B08448.10;10553 B08448.11;10846 B08448.12;10560 B08448.13;10853 B08448.14;11589 B08448.15;11744 B08448.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1445061) 16777216, degreeTerms% "01637 1;01638 -1;07146 -1;07347 -1;07668 -1;07971 -1;09920 -1;10152 -1;10553 -1;10846 -1;09927 -1;10159 -1;10560 -1;10853 -1;11190 -1;11415 -1;11589 -1;11744 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01638 B08448.0;07146 B08448.17;07347 B08448.18;07668 B08448.9;07971 B08448.10;09920 B08448.19;10152 B08448.20;10553 B08448.11;10846 B08448.12;09927 B08448.21;10159 B08448.22;10560 B08448.13;10853 B08448.14;11190 B08448.23;11415 B08448.24;11589 B08448.15;11744 B08448.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (407297) 67108864, degreeTerms% "01637 1;01643 -1;05347 -1;05786 -1;06558 -1;06948 -1;09920 -1;10152 -1;10553 -1;10846 -1;08425 -1;08519 -1;09285 -1;09450 -1;11190 -1;11415 -1;11589 -1;11744 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01643 B08448.0;05347 B08448.25;05786 B08448.26;06558 B08448.3;06948 B08448.4;08425 B08448.27;08519 B08448.28;09285 B08448.7;09450 B08448.8;09920 B08448.19;10152 B08448.20;10553 B08448.11;10846 B08448.12;11190 B08448.23;11415 B08448.24;11589 B08448.15;11744 B08448.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-45735) 1048576, degreeTerms% "01637 1;01640 -1;05361 -1;05791 -1;06572 -1;06955 -1;09927 -1;10159 -1;10560 -1;10853 -1;08425 -1;08519 -1;09285 -1;09450 -1;11190 -1;11415 -1;11589 -1;11744 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01640 B08448.0;05361 B08448.29;05791 B08448.30;06572 B08448.5;06955 B08448.6;08425 B08448.27;08519 B08448.28;09285 B08448.7;09450 B08448.8;09927 B08448.21;10159 B08448.22;10560 B08448.13;10853 B08448.14;11190 B08448.23;11415 B08448.24;11589 B08448.15;11744 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3076163) 67108864, degreeTerms% "07142 1;07148 -1;16800 -1;17472 -1;19410 -1;20076 -1;19912 -1;20254 -1;23556 -1;23748 -1;24527 -1;25097 -1;26549 -1;28206 -1;27664 -1;28742 -1;32289 -1;32801 -1;24528 -1;25098 -1;26550 -1;28207 -1;27665 -1;28743 -1;32290 -1;32802 -1;34693 -1;34761 -1;34882 -1;35181 -1;34980 -1;35237 -1;35332 -1;35444 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07148 B08448.31;16800 B08448.32;17472 B08448.33;19410 B08448.34;20076 B08448.35;19912 B08448.36;20254 B08448.37;23556 B08448.38;23748 B08448.39;24527 B08448.40;25097 B08448.41;26549 B08448.42;28206 B08448.43;27664 B08448.44;28742 B08448.45;32289 B08448.46;32801 B08448.47;24528 B08448.48;25098 B08448.49;26550 B08448.50;28207 B08448.51;27665 B08448.52;28743 B08448.53;32290 B08448.54;32802 B08448.55;34693 B08448.56;34761 B08448.57;34882 B08448.58;35181 B08448.59;34980 B08448.60;35237 B08448.61;35332 B08448.62;35444 B08448.63"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-841735) 67108864, degreeTerms% "07142 1;07147 -1;17041 -1;17472 -1;19439 -1;20076 -1;20124 -1;20254 -1;23674 -1;23748 -1;24723 -1;25097 -1;26601 -1;28206 -1;28500 -1;28742 -1;32657 -1;32801 -1;24736 -1;25098 -1;26603 -1;28207 -1;28501 -1;28743 -1;32658 -1;32802 -1;34726 -1;34761 -1;35150 -1;35181 -1;35206 -1;35237 -1;35383 -1;35444 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07147 B08448.31;17041 B08448.64;17472 B08448.33;19439 B08448.65;20076 B08448.35;20124 B08448.66;20254 B08448.37;23674 B08448.67;23748 B08448.39;24723 B08448.68;25097 B08448.41;26601 B08448.69;28206 B08448.43;28500 B08448.70;28742 B08448.45;32657 B08448.71;32801 B08448.47;24736 B08448.72;25098 B08448.49;26603 B08448.73;28207 B08448.51;28501 B08448.74;28743 B08448.53;32658 B08448.75;32802 B08448.55;34726 B08448.76;34761 B08448.57;35150 B08448.77;35181 B08448.59;35206 B08448.78;35237 B08448.61;35383 B08448.79;35444 B08448.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (340277) 33554432, degreeTerms% "07142 1;07146 -1;17736 -1;19410 -1;19439 -1;20076 -1;23509 -1;23556 -1;23674 -1;23748 -1;22713 -1;26549 -1;26601 -1;28206 -1;32168 -1;32289 -1;32657 -1;32801 -1;22717 -1;26550 -1;26603 -1;28207 -1;32169 -1;32290 -1;32658 -1;32802 -1;30489 -1;34882 -1;35150 -1;35181 -1;35281 -1;35332 -1;35383 -1;35444 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07146 B08448.31;17736 B08448.80;19410 B08448.34;19439 B08448.65;20076 B08448.35;23509 B08448.81;23556 B08448.38;23674 B08448.67;23748 B08448.39;22713 B08448.82;26549 B08448.42;26601 B08448.69;28206 B08448.43;32168 B08448.83;32289 B08448.46;32657 B08448.71;32801 B08448.47;22717 B08448.84;26550 B08448.50;26603 B08448.73;28207 B08448.51;32169 B08448.85;32290 B08448.54;32658 B08448.75;32802 B08448.55;30489 B08448.86;34882 B08448.58;35150 B08448.77;35181 B08448.59;35281 B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (798925) 67108864, degreeTerms% "07142 1;07145 -1;19401 -1;19912 -1;20124 -1;20254 -1;23509 -1;23556 -1;23674 -1;23748 -1;27537 -1;27664 -1;28500 -1;28742 -1;32168 -1;32289 -1;32657 -1;32801 -1;27538 -1;27665 -1;28501 -1;28743 -1;32169 -1;32290 -1;32658 -1;32802 -1;34938 -1;34980 -1;35206 -1;35237 -1;35281 -1;35332 -1;35383 -1;35444 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07145 B08448.31;19401 B08448.88;19912 B08448.36;20124 B08448.66;20254 B08448.37;23509 B08448.81;23556 B08448.38;23674 B08448.67;23748 B08448.39;27537 B08448.89;27664 B08448.44;28500 B08448.70;28742 B08448.45;32168 B08448.83;32289 B08448.46;32657 B08448.71;32801 B08448.47;27538 B08448.90;27665 B08448.52;28501 B08448.74;28743 B08448.53;32169 B08448.85;32290 B08448.54;32658 B08448.75;32802 B08448.55;34938 B08448.91;34980 B08448.60;35206 B08448.78;35237 B08448.61;35281 B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (961987) 33554432, degreeTerms% "07142 1;07144 -1;21832 -1;24527 -1;24723 -1;25097 -1;22713 -1;26549 -1;26601 -1;28206 -1;27537 -1;27664 -1;28500 -1;28742 -1;32168 -1;32289 -1;32657 -1;32801 -1;28087 -1;34693 -1;34726 -1;34761 -1;30489 -1;34882 -1;35150 -1;35181 -1;34938 -1;34980 -1;35206 -1;35237 -1;35281 -1;35332 -1;35383 -1;35444 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07144 B08448.31;21832 B08448.92;24527 B08448.40;24723 B08448.68;25097 B08448.41;22713 B08448.82;26549 B08448.42;26601 B08448.69;28206 B08448.43;27537 B08448.89;27664 B08448.44;28500 B08448.70;28742 B08448.45;32168 B08448.83;32289 B08448.46;32657 B08448.71;32801 B08448.47;28087 B08448.93;34693 B08448.56;34726 B08448.76;34761 B08448.57;30489 B08448.86;34882 B08448.58;35150 B08448.77;35181 B08448.59;34938 B08448.91;34980 B08448.60;35206 B08448.78;35237 B08448.61;35281 B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (789857) 33554432, degreeTerms% "07142 1;07143 -1;21847 -1;24528 -1;24736 -1;25098 -1;22717 -1;26550 -1;26603 -1;28207 -1;27538 -1;27665 -1;28501 -1;28743 -1;32169 -1;32290 -1;32658 -1;32802 -1;28087 -1;34693 -1;34726 -1;34761 -1;30489 -1;34882 -1;35150 -1;35181 -1;34938 -1;34980 -1;35206 -1;35237 -1;35281 -1;35332 -1;35383 -1;35444 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07143 B08448.31;21847 B08448.94;24528 B08448.48;24736 B08448.72;25098 B08448.49;22717 B08448.84;26550 B08448.50;26603 B08448.73;28207 B08448.51;27538 B08448.90;27665 B08448.52;28501 B08448.74;28743 B08448.53;32169 B08448.85;32290 B08448.54;32658 B08448.75;32802 B08448.55;28087 B08448.93;34693 B08448.56;34726 B08448.76;34761 B08448.57;30489 B08448.86;34882 B08448.58;35150 B08448.77;35181 B08448.59;34938 B08448.91;34980 B08448.60;35206 B08448.78;35237 B08448.61;35281 B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-68077) 4194304, degreeTerms% "07149 1;07154 -1;16801 -1;17473 -1;19406 -1;20078 -1;19913 -1;20256 -1;23558 -1;23751 -1;24529 -2;25099 -2;26544 -2;28209 -2;27667 -2;28745 -2;32294 -2;32806 -2;34694 -1;34762 -1;34883 -1;35182 -1;34981 -1;35238 -1;35333 -1;35445 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07154 B08448.31;16801 B08448.32;17473 B08448.33;19406 B08448.34;20078 B08448.35;19913 B08448.36;20256 B08448.37;23558 B08448.38;23751 B08448.39;24529 B08448.40;25099 B08448.41;26544 B08448.42;28209 B08448.43;27667 B08448.44;28745 B08448.45;32294 B08448.46;32806 B08448.47;24529 B08448.48;25099 B08448.49;26544 B08448.50;28209 B08448.51;27667 B08448.52;28745 B08448.53;32294 B08448.54;32806 B08448.55;34694 B08448.56;34762 B08448.57;34883 B08448.58;35182 B08448.59;34981 B08448.60;35238 B08448.61;35333 B08448.62;35445 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (128575) 67108864, degreeTerms% "07149 1;07153 -1;17051 -1;17473 -1;19437 -1;20078 -1;20126 -1;20256 -1;23677 -1;23751 -1;24744 -2;25099 -2;26599 -2;28209 -2;28503 -2;28745 -2;32662 -2;32806 -2;34728 -1;34762 -1;35151 -1;35182 -1;35207 -1;35238 -1;35384 -1;35445 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07153 B08448.31;17051 B08448.64;17473 B08448.33;19437 B08448.65;20078 B08448.35;20126 B08448.66;20256 B08448.37;23677 B08448.67;23751 B08448.39;24744 B08448.68;25099 B08448.41;26599 B08448.69;28209 B08448.43;28503 B08448.70;28745 B08448.45;32662 B08448.71;32806 B08448.47;24744 B08448.72;25099 B08448.49;26599 B08448.73;28209 B08448.51;28503 B08448.74;28745 B08448.53;32662 B08448.75;32806 B08448.55;34728 B08448.76;34762 B08448.57;35151 B08448.77;35182 B08448.59;35207 B08448.78;35238 B08448.61;35384 B08448.79;35445 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (326441) 67108864, degreeTerms% "07149 1;07152 -1;17733 -1;19406 -1;19437 -1;20078 -1;23510 -1;23558 -1;23677 -1;23751 -1;22711 -2;26544 -2;26599 -2;28209 -2;32173 -2;32294 -2;32662 -2;32806 -2;30487 -1;34883 -1;35151 -1;35182 -1;35282 -1;35333 -1;35384 -1;35445 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07152 B08448.31;17733 B08448.80;19406 B08448.34;19437 B08448.65;20078 B08448.35;23510 B08448.81;23558 B08448.38;23677 B08448.67;23751 B08448.39;22711 B08448.82;26544 B08448.42;26599 B08448.69;28209 B08448.43;32173 B08448.83;32294 B08448.46;32662 B08448.71;32806 B08448.47;22711 B08448.84;26544 B08448.50;26599 B08448.73;28209 B08448.51;32173 B08448.85;32294 B08448.54;32662 B08448.75;32806 B08448.55;30487 B08448.86;34883 B08448.58;35151 B08448.77;35182 B08448.59;35282 B08448.87;35333 B08448.62;35384 B08448.79;35445 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3211485) 67108864, degreeTerms% "07149 1;07151 -1;19384 -1;19913 -1;20126 -1;20256 -1;23510 -1;23558 -1;23677 -1;23751 -1;27536 -2;27667 -2;28503 -2;28745 -2;32173 -2;32294 -2;32662 -2;32806 -2;34939 -1;34981 -1;35207 -1;35238 -1;35282 -1;35333 -1;35384 -1;35445 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07151 B08448.31;19384 B08448.88;19913 B08448.36;20126 B08448.66;20256 B08448.37;23510 B08448.81;23558 B08448.38;23677 B08448.67;23751 B08448.39;27536 B08448.89;27667 B08448.44;28503 B08448.70;28745 B08448.45;32173 B08448.83;32294 B08448.46;32662 B08448.71;32806 B08448.47;27536 B08448.90;27667 B08448.52;28503 B08448.74;28745 B08448.53;32173 B08448.85;32294 B08448.54;32662 B08448.75;32806 B08448.55;34939 B08448.91;34981 B08448.60;35207 B08448.78;35238 B08448.61;35282 B08448.87;35333 B08448.62;35384 B08448.79;35445 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2471047) 67108864, degreeTerms% "07149 1;07150 -1;21844 -1;24529 -1;24744 -1;25099 -1;22711 -1;26544 -1;26599 -1;28209 -1;27536 -1;27667 -1;28503 -1;28745 -1;32173 -1;32294 -1;32662 -1;32806 -1;28096 -1;34694 -1;34728 -1;34762 -1;30487 -1;34883 -1;35151 -1;35182 -1;34939 -1;34981 -1;35207 -1;35238 -1;35282 -1;35333 -1;35384 -1;35445 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07150 B08448.95;21844 B08448.92;24529 B08448.40;24744 B08448.68;25099 B08448.41;22711 B08448.82;26544 B08448.42;26599 B08448.69;28209 B08448.43;27536 B08448.89;27667 B08448.44;28503 B08448.70;28745 B08448.45;32173 B08448.83;32294 B08448.46;32662 B08448.71;32806 B08448.47;28096 B08448.93;34694 B08448.56;34728 B08448.76;34762 B08448.57;30487 B08448.86;34883 B08448.58;35151 B08448.77;35182 B08448.59;34939 B08448.91;34981 B08448.60;35207 B08448.78;35238 B08448.61;35282 B08448.87;35333 B08448.62;35384 B08448.79;35445 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2471047) 67108864, degreeTerms% "07149 1;07150 -1;21844 -1;24529 -1;24744 -1;25099 -1;22711 -1;26544 -1;26599 -1;28209 -1;27536 -1;27667 -1;28503 -1;28745 -1;32173 -1;32294 -1;32662 -1;32806 -1;28096 -1;34694 -1;34728 -1;34762 -1;30487 -1;34883 -1;35151 -1;35182 -1;34939 -1;34981 -1;35207 -1;35238 -1;35282 -1;35333 -1;35384 -1;35445 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3054623) 67108864, degreeTerms% "00595 1;00605 -1;01535 -1;01786 -1;02800 -1;03350 -1;02939 -1;03475 -1;03531 -1;03713 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00605 B08448.96;01535 B08448.0;01786 B08448.97;02800 B08448.98;03350 B08448.99;02939 B08448.100;03475 B08448.101;03531 B08448.102;03713 B08448.103"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1475069) 67108864, degreeTerms% "00595 1;00601 -1;01667 -1;01786 -1;03025 -1;03350 -1;03065 -1;03475 -1;03606 -1;03713 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00601 B08448.96;01667 B08448.104;01786 B08448.97;03025 B08448.105;03350 B08448.99;03065 B08448.106;03475 B08448.101;03606 B08448.107;03713 B08448.103"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1248037) 33554432, degreeTerms% "00595 1;00598 -1;02038 -1;02800 -1;03025 -1;03350 -1;03095 -1;03531 -1;03606 -1;03713 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00598 B08448.96;02038 B08448.108;02800 B08448.98;03025 B08448.105;03350 B08448.99;03095 B08448.109;03531 B08448.102;03606 B08448.107;03713 B08448.103"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-395851) 16777216, degreeTerms% "00595 1;00596 -1;02249 -1;02939 -1;03065 -1;03475 -1;03095 -1;03531 -1;03606 -1;03713 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00596 B08448.96;02249 B08448.110;02939 B08448.100;03065 B08448.106;03475 B08448.101;03095 B08448.109;03531 B08448.102;03606 B08448.107;03713 B08448.103"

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1060177) 67108864, degreeTerms% "01521 1;01536 -1;04151 -1;04395 -1;07359 -1;07984 -1;05687 -1;06856 -1;10113 -1;10795 -1;05741 -1;06911 -1;10139 -1;10826 -1;08479 -1;09403 -1;11341 -1;11681 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01536 B08448.0;04151 B08448.111;04395 B08448.2;05687 B08448.112;06856 B08448.4;05741 B08448.113;06911 B08448.6;08479 B08448.28;09403 B08448.8;07359 B08448.114;07984 B08448.10;10113 B08448.115;10795 B08448.116;10139 B08448.117;10826 B08448.118;11341 B08448.24;11681 B08448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1054465) 67108864, degreeTerms% "01521 1;01531 -1;04273 -1;04395 -1;07681 -1;07984 -1;06460 -1;06856 -1;10476 -1;10795 -1;06509 -1;06911 -1;10581 -1;10826 -1;09218 -1;09403 -1;11526 -1;11681 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01531 B08448.0;04273 B08448.119;04395 B08448.2;06460 B08448.3;06856 B08448.4;06509 B08448.5;06911 B08448.6;09218 B08448.7;09403 B08448.8;07681 B08448.9;07984 B08448.10;10476 B08448.11;10795 B08448.116;10581 B08448.13;10826 B08448.118;11526 B08448.15;11681 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-512867) 67108864, degreeTerms% "01521 1;01522 -1;07159 -1;07359 -1;07681 -1;07984 -1;09857 -1;10113 -1;10476 -1;10795 -1;09948 -1;10139 -1;10581 -1;10826 -1;11116 -1;11341 -1;11526 -1;11681 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01522 B08448.0;07159 B08448.17;07359 B08448.114;07681 B08448.9;07984 B08448.10;09857 B08448.19;10113 B08448.115;10476 B08448.11;10795 B08448.116;09948 B08448.21;10139 B08448.117;10581 B08448.13;10826 B08448.118;11116 B08448.23;11341 B08448.24;11526 B08448.15;11681 B08448.16"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-137439) 67108864, degreeTerms% "01521 1;01527 -1;05214 -1;05687 -1;06460 -1;06856 -1;09857 -1;10113 -1;10476 -1;10795 -1;08338 -1;08479 -1;09218 -1;09403 -1;11116 -1;11341 -1;11526 -1;11681 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01527 B08448.0;05214 B08448.25;05687 B08448.112;06460 B08448.3;06856 B08448.4;08338 B08448.27;08479 B08448.28;09218 B08448.7;09403 B08448.8;09857 B08448.19;10113 B08448.115;10476 B08448.11;10795 B08448.116;11116 B08448.23;11341 B08448.24;11526 B08448.15;11681 B08448.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-711379) 33554432, degreeTerms% "01521 1;01524 -1;05305 -1;05741 -1;06509 -1;06911 -1;09948 -1;10139 -1;10581 -1;10826 -1;08338 -1;08479 -1;09218 -1;09403 -1;11116 -1;11341 -1;11526 -1;11681 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01524 B08448.0;05305 B08448.29;05741 B08448.113;06509 B08448.5;06911 B08448.6;08338 B08448.27;08479 B08448.28;09218 B08448.7;09403 B08448.8;09948 B08448.21;10139 B08448.117;10581 B08448.13;10826 B08448.118;11116 B08448.23;11341 B08448.24;11526 B08448.15;11681 B08448.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-591213) 67108864, degreeTerms% "07155 1;07161 -1;16802 -1;17474 -1;19426 -1;20085 -1;19915 -1;20257 -1;23560 -1;23752 -1;24516 -1;25101 -1;26576 -1;28220 -1;27654 -1;28730 -1;32295 -1;32807 -1;24530 -1;25109 -1;26587 -1;28228 -1;27669 -1;28747 -1;32303 -1;32816 -1;34685 -1;34763 -1;34884 -1;35183 -1;34982 -1;35239 -1;35334 -1;35446 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07161 B08448.31;16802 B08448.32;17474 B08448.33;19426 B08448.34;20085 B08448.35;19915 B08448.36;20257 B08448.37;23560 B08448.38;23752 B08448.39;24516 B08448.120;25101 B08448.41;26576 B08448.42;28220 B08448.43;27654 B08448.44;28730 B08448.45;32295 B08448.46;32807 B08448.47;24530 B08448.121;25109 B08448.49;26587 B08448.50;28228 B08448.51;27669 B08448.52;28747 B08448.53;32303 B08448.54;32816 B08448.55;34685 B08448.56;34763 B08448.57;34884 B08448.58;35183 B08448.59;34982 B08448.60;35239 B08448.61;35334 B08448.62;35446 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-194203) 33554432, degreeTerms% "07155 1;07160 -1;17052 -1;17474 -1;19464 -1;20085 -1;20127 -1;20257 -1;23678 -1;23752 -1;24746 -1;25101 -1;26646 -1;28220 -1;28488 -1;28730 -1;32663 -1;32807 -1;24750 -1;25109 -1;26649 -1;28228 -1;28505 -1;28747 -1;32672 -1;32816 -1;34729 -1;34763 -1;35152 -1;35183 -1;35208 -1;35239 -1;35385 -1;35446 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07160 B08448.31;17052 B08448.64;17474 B08448.33;19464 B08448.65;20085 B08448.35;20127 B08448.66;20257 B08448.37;23678 B08448.67;23752 B08448.39;24746 B08448.68;25101 B08448.41;26646 B08448.69;28220 B08448.43;28488 B08448.70;28730 B08448.45;32663 B08448.71;32807 B08448.47;24750 B08448.72;25109 B08448.49;26649 B08448.73;28228 B08448.51;28505 B08448.74;28747 B08448.53;32672 B08448.75;32816 B08448.55;34729 B08448.76;34763 B08448.57;35152 B08448.77;35183 B08448.59;35208 B08448.78;35239 B08448.61;35385 B08448.79;35446 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-650187) 67108864, degreeTerms% "07155 1;07159 -1;17745 -1;19426 -1;19464 -1;20085 -1;23512 -1;23560 -1;23678 -1;23752 -1;22733 -1;26576 -1;26646 -1;28220 -1;32174 -1;32295 -1;32663 -1;32807 -1;22751 -1;26587 -1;26649 -1;28228 -1;32182 -1;32303 -1;32672 -1;32816 -1;30503 -1;34884 -1;35152 -1;35183 -1;35283 -1;35334 -1;35385 -1;35446 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07159 B08448.31;17745 B08448.80;19426 B08448.34;19464 B08448.65;20085 B08448.35;23512 B08448.81;23560 B08448.38;23678 B08448.67;23752 B08448.39;22733 B08448.82;26576 B08448.42;26646 B08448.69;28220 B08448.43;32174 B08448.83;32295 B08448.46;32663 B08448.71;32807 B08448.47;22751 B08448.84;26587 B08448.50;26649 B08448.73;28228 B08448.51;32182 B08448.85;32303 B08448.54;32672 B08448.75;32816 B08448.55;30503 B08448.86;34884 B08448.58;35152 B08448.77;35183 B08448.59;35283 B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-549939) 16777216, degreeTerms% "07155 1;07158 -1;19395 -1;19915 -1;20127 -1;20257 -1;23512 -1;23560 -1;23678 -1;23752 -1;27519 -1;27654 -1;28488 -1;28730 -1;32174 -1;32295 -1;32663 -1;32807 -1;27527 -1;27669 -1;28505 -1;28747 -1;32182 -1;32303 -1;32672 -1;32816 -1;34940 -1;34982 -1;35208 -1;35239 -1;35283 -1;35334 -1;35385 -1;35446 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07158 B08448.31;19395 B08448.88;19915 B08448.36;20127 B08448.66;20257 B08448.37;23512 B08448.81;23560 B08448.38;23678 B08448.67;23752 B08448.39;27519 B08448.89;27654 B08448.44;28488 B08448.70;28730 B08448.45;32174 B08448.83;32295 B08448.46;32663 B08448.71;32807 B08448.47;27527 B08448.90;27669 B08448.52;28505 B08448.74;28747 B08448.53;32182 B08448.85;32303 B08448.54;32672 B08448.75;32816 B08448.55;34940 B08448.91;34982 B08448.60;35208 B08448.78;35239 B08448.61;35283 B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (148457) 33554432, degreeTerms% "07155 1;07157 -1;21822 -1;24516 -1;24746 -1;25101 -1;22733 -1;26576 -1;26646 -1;28220 -1;27519 -1;27654 -1;28488 -1;28730 -1;32174 -1;32295 -1;32663 -1;32807 -1;28074 -1;34685 -1;34729 -1;34763 -1;30503 -1;34884 -1;35152 -1;35183 -1;34940 -1;34982 -1;35208 -1;35239 -1;35283 -1;35334 -1;35385 -1;35446 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07157 B08448.31;21822 B08448.92;24516 B08448.120;24746 B08448.68;25101 B08448.41;22733 B08448.82;26576 B08448.42;26646 B08448.69;28220 B08448.43;27519 B08448.89;27654 B08448.44;28488 B08448.70;28730 B08448.45;32174 B08448.83;32295 B08448.46;32663 B08448.71;32807 B08448.47;28074 B08448.93;34685 B08448.56;34729 B08448.76;34763 B08448.57;30503 B08448.86;34884 B08448.58;35152 B08448.77;35183 B08448.59;34940 B08448.91;34982 B08448.60;35208 B08448.78;35239 B08448.61;35283 B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (109081) 16777216, degreeTerms% "07155 1;07156 -1;21855 -1;24530 -1;24750 -1;25109 -1;22751 -1;26587 -1;26649 -1;28228 -1;27527 -1;27669 -1;28505 -1;28747 -1;32182 -1;32303 -1;32672 -1;32816 -1;28074 -1;34685 -1;34729 -1;34763 -1;30503 -1;34884 -1;35152 -1;35183 -1;34940 -1;34982 -1;35208 -1;35239 -1;35283 -1;35334 -1;35385 -1;35446 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07156 B08448.31;21855 B08448.94;24530 B08448.121;24750 B08448.72;25109 B08448.49;22751 B08448.84;26587 B08448.50;26649 B08448.73;28228 B08448.51;27527 B08448.90;27669 B08448.52;28505 B08448.74;28747 B08448.53;32182 B08448.85;32303 B08448.54;32672 B08448.75;32816 B08448.55;28074 B08448.93;34685 B08448.56;34729 B08448.76;34763 B08448.57;30503 B08448.86;34884 B08448.58;35152 B08448.77;35183 B08448.59;34940 B08448.91;34982 B08448.60;35208 B08448.78;35239 B08448.61;35283 B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3166419) 33554432, degreeTerms% "00623 1;00630 -1;01552 -1;01802 -1;02834 -2;03387 -2;03544 -1;03726 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00630 B08448.96;01552 B08448.0;01802 B08448.97;02834 B08448.98;03387 B08448.99;02834 B08448.100;03387 B08448.101;03544 B08448.102;03726 B08448.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2783309) 33554432, degreeTerms% "00623 1;00627 -1;01685 -1;01802 -1;03044 -2;03387 -2;03623 -1;03726 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00627 B08448.96;01685 B08448.104;01802 B08448.97;03044 B08448.122;03387 B08448.99;03044 B08448.106;03387 B08448.101;03623 B08448.123;03726 B08448.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3529287) 67108864, degreeTerms% "00623 1;00624 -1;02117 -1;02834 -1;03044 -1;03387 -1;03153 -1;03544 -1;03623 -1;03726 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00624 B08448.124;02117 B08448.108;02834 B08448.98;03044 B08448.122;03387 B08448.99;03153 B08448.109;03544 B08448.102;03623 B08448.123;03726 B08448.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3529287) 67108864, degreeTerms% "00623 1;00624 -1;02117 -1;02834 -1;03044 -1;03387 -1;03153 -1;03544 -1;03623 -1;03726 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-328061) 67108864, degreeTerms% "01542 1;01553 -1;04157 -1;04401 -1;07364 -1;07990 -1;05699 -2;06869 -2;10118 -2;10800 -2;08485 -1;09409 -1;11348 -1;11688 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01553 B08448.0;04157 B08448.111;04401 B08448.2;05699 B08448.112;06869 B08448.4;05699 B08448.113;06869 B08448.6;08485 B08448.28;09409 B08448.8;07364 B08448.114;07990 B08448.10;10118 B08448.115;10800 B08448.116;10118 B08448.117;10800 B08448.118;11348 B08448.24;11688 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-52409) 4194304, degreeTerms% "01542 1;01549 -1;04280 -1;04401 -1;07687 -1;07990 -1;06467 -2;06869 -2;10490 -2;10800 -2;09225 -1;09409 -1;11533 -1;11688 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01549 B08448.0;04280 B08448.119;04401 B08448.2;06467 B08448.3;06869 B08448.4;06467 B08448.5;06869 B08448.6;09225 B08448.7;09409 B08448.8;07687 B08448.9;07990 B08448.10;10490 B08448.11;10800 B08448.116;10490 B08448.13;10800 B08448.118;11533 B08448.15;11688 B08448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-644623) 16777216, degreeTerms% "01542 1;01543 -1;07165 -1;07364 -1;07687 -1;07990 -1;09871 -2;10118 -2;10490 -2;10800 -2;11123 -1;11348 -1;11533 -1;11688 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01543 B08448.0;07165 B08448.17;07364 B08448.114;07687 B08448.9;07990 B08448.10;09871 B08448.19;10118 B08448.115;10490 B08448.11;10800 B08448.116;09871 B08448.21;10118 B08448.117;10490 B08448.13;10800 B08448.118;11123 B08448.23;11348 B08448.24;11533 B08448.15;11688 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-285837) 16777216, degreeTerms% "01542 1;01545 -1;05228 -1;05699 -1;06467 -1;06869 -1;09871 -1;10118 -1;10490 -1;10800 -1;08345 -1;08485 -1;09225 -1;09409 -1;11123 -1;11348 -1;11533 -1;11688 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01545 B08448.125;05228 B08448.25;05699 B08448.112;06467 B08448.3;06869 B08448.4;08345 B08448.27;08485 B08448.28;09225 B08448.7;09409 B08448.8;09871 B08448.19;10118 B08448.115;10490 B08448.11;10800 B08448.116;11123 B08448.23;11348 B08448.24;11533 B08448.15;11688 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-285837) 16777216, degreeTerms% "01542 1;01545 -1;05228 -1;05699 -1;06467 -1;06869 -1;09871 -1;10118 -1;10490 -1;10800 -1;08345 -1;08485 -1;09225 -1;09409 -1;11123 -1;11348 -1;11533 -1;11688 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-64087) 4194304, degreeTerms% "07162 1;07167 -1;16803 -1;17475 -1;19427 -1;20086 -1;19916 -1;20258 -1;23561 -1;23753 -1;24519 -2;25103 -2;26578 -2;28221 -2;27656 -2;28732 -2;32296 -2;32808 -2;34686 -1;34764 -1;34885 -1;35184 -1;34983 -1;35240 -1;35335 -1;35447 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07167 B08448.31;16803 B08448.32;17475 B08448.33;19427 B08448.34;20086 B08448.35;19916 B08448.36;20258 B08448.37;23561 B08448.38;23753 B08448.39;24519 B08448.120;25103 B08448.41;26578 B08448.42;28221 B08448.43;27656 B08448.44;28732 B08448.45;32296 B08448.46;32808 B08448.47;24519 B08448.121;25103 B08448.49;26578 B08448.50;28221 B08448.51;27656 B08448.52;28732 B08448.53;32296 B08448.54;32808 B08448.55;34686 B08448.56;34764 B08448.57;34885 B08448.58;35184 B08448.59;34983 B08448.60;35240 B08448.61;35335 B08448.62;35447 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-50083) 8388608, degreeTerms% "07162 1;07166 -1;17053 -1;17475 -1;19465 -1;20086 -1;20128 -1;20258 -1;23679 -1;23753 -1;24747 -2;25103 -2;26647 -2;28221 -2;28490 -2;28732 -2;32664 -2;32808 -2;34730 -1;34764 -1;35153 -1;35184 -1;35209 -1;35240 -1;35386 -1;35447 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07166 B08448.31;17053 B08448.64;17475 B08448.33;19465 B08448.65;20086 B08448.35;20128 B08448.66;20258 B08448.37;23679 B08448.67;23753 B08448.39;24747 B08448.68;25103 B08448.41;26647 B08448.69;28221 B08448.43;28490 B08448.70;28732 B08448.45;32664 B08448.71;32808 B08448.47;24747 B08448.72;25103 B08448.49;26647 B08448.73;28221 B08448.51;28490 B08448.74;28732 B08448.53;32664 B08448.75;32808 B08448.55;34730 B08448.76;34764 B08448.57;35153 B08448.77;35184 B08448.59;35209 B08448.78;35240 B08448.61;35386 B08448.79;35447 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3892283) 33554432, degreeTerms% "07162 1;07165 -1;17746 -1;19427 -1;19465 -1;20086 -1;23513 -1;23561 -1;23679 -1;23753 -1;22737 -2;26578 -2;26647 -2;28221 -2;32175 -2;32296 -2;32664 -2;32808 -2;30506 -1;34885 -1;35153 -1;35184 -1;35284 -1;35335 -1;35386 -1;35447 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07165 B08448.31;17746 B08448.80;19427 B08448.34;19465 B08448.65;20086 B08448.35;23513 B08448.81;23561 B08448.38;23679 B08448.67;23753 B08448.39;22737 B08448.82;26578 B08448.42;26647 B08448.69;28221 B08448.43;32175 B08448.83;32296 B08448.46;32664 B08448.71;32808 B08448.47;22737 B08448.84;26578 B08448.50;26647 B08448.73;28221 B08448.51;32175 B08448.85;32296 B08448.54;32664 B08448.75;32808 B08448.55;30506 B08448.86;34885 B08448.58;35153 B08448.77;35184 B08448.59;35284 B08448.87;35335 B08448.62;35386 B08448.79;35447 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-10740149) 67108864, degreeTerms% "07162 1;07164 -1;19396 -1;19916 -1;20128 -1;20258 -1;23513 -1;23561 -1;23679 -1;23753 -1;27520 -2;27656 -2;28490 -2;28732 -2;32175 -2;32296 -2;32664 -2;32808 -2;34941 -1;34983 -1;35209 -1;35240 -1;35284 -1;35335 -1;35386 -1;35447 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07164 B08448.31;19396 B08448.88;19916 B08448.36;20128 B08448.66;20258 B08448.37;23513 B08448.81;23561 B08448.38;23679 B08448.67;23753 B08448.39;27520 B08448.89;27656 B08448.44;28490 B08448.70;28732 B08448.45;32175 B08448.83;32296 B08448.46;32664 B08448.71;32808 B08448.47;27520 B08448.90;27656 B08448.52;28490 B08448.74;28732 B08448.53;32175 B08448.85;32296 B08448.54;32664 B08448.75;32808 B08448.55;34941 B08448.91;34983 B08448.60;35209 B08448.78;35240 B08448.61;35284 B08448.87;35335 B08448.62;35386 B08448.79;35447 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-154945) 16777216, degreeTerms% "07162 1;07163 -1;21828 -1;24519 -1;24747 -1;25103 -1;22737 -1;26578 -1;26647 -1;28221 -1;27520 -1;27656 -1;28490 -1;28732 -1;32175 -1;32296 -1;32664 -1;32808 -1;28077 -1;34686 -1;34730 -1;34764 -1;30506 -1;34885 -1;35153 -1;35184 -1;34941 -1;34983 -1;35209 -1;35240 -1;35284 -1;35335 -1;35386 -1;35447 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07163 B08448.95;21828 B08448.92;24519 B08448.120;24747 B08448.68;25103 B08448.41;22737 B08448.82;26578 B08448.42;26647 B08448.69;28221 B08448.43;27520 B08448.89;27656 B08448.44;28490 B08448.70;28732 B08448.45;32175 B08448.83;32296 B08448.46;32664 B08448.71;32808 B08448.47;28077 B08448.93;34686 B08448.56;34730 B08448.76;34764 B08448.57;30506 B08448.86;34885 B08448.58;35153 B08448.77;35184 B08448.59;34941 B08448.91;34983 B08448.60;35209 B08448.78;35240 B08448.61;35284 B08448.87;35335 B08448.62;35386 B08448.79;35447 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-154945) 16777216, degreeTerms% "07162 1;07163 -1;21828 -1;24519 -1;24747 -1;25103 -1;22737 -1;26578 -1;26647 -1;28221 -1;27520 -1;27656 -1;28490 -1;28732 -1;32175 -1;32296 -1;32664 -1;32808 -1;28077 -1;34686 -1;34730 -1;34764 -1;30506 -1;34885 -1;35153 -1;35184 -1;34941 -1;34983 -1;35209 -1;35240 -1;35284 -1;35335 -1;35386 -1;35447 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1928241) 33554432, degreeTerms% "00644 1;00650 -1;01593 -1;01814 -1;02876 -1;03403 -1;03015 -1;03487 -1;03576 -1;03740 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00650 B08448.96;01593 B08448.104;01814 B08448.97;02876 B08448.105;03403 B08448.99;03015 B08448.126;03487 B08448.101;03576 B08448.107;03740 B08448.103"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1847301) 67108864, degreeTerms% "00644 1;00654 -1;01588 -1;01814 -1;02867 -1;03403 -1;03006 -1;03487 -1;03564 -1;03740 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00654 B08448.96;01588 B08448.0;01814 B08448.97;02867 B08448.98;03403 B08448.99;03006 B08448.100;03487 B08448.101;03564 B08448.102;03740 B08448.103"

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

end EN.Certificate.ReplayDegreeRows.Rows08480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1313465) 33554432, degreeTerms% "00644 1;00647 -1;02055 -1;02876 -1;02867 -1;03403 -1;03113 -1;03576 -1;03564 -1;03740 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00647 B08448.96;02055 B08448.108;02867 B08448.98;02876 B08448.105;03403 B08448.99;03113 B08448.109;03564 B08448.102;03576 B08448.107;03740 B08448.103"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1496121) 33554432, degreeTerms% "00644 1;00645 -1;02266 -1;03015 -1;03006 -1;03487 -1;03113 -1;03576 -1;03564 -1;03740 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00645 B08448.96;02266 B08448.110;03006 B08448.100;03015 B08448.126;03487 B08448.101;03113 B08448.109;03564 B08448.102;03576 B08448.107;03740 B08448.103"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10881) 4194304, degreeTerms% "01579 1;01594 -1;04169 -1;04413 -1;07370 -1;08004 -1;05720 -1;06883 -1;10126 -1;10813 -1;05774 -1;06930 -1;10172 -1;10866 -1;08501 -1;09426 -1;11382 -1;11719 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01594 B08448.0;04169 B08448.111;04413 B08448.2;05720 B08448.112;06883 B08448.4;05774 B08448.113;06930 B08448.6;08501 B08448.28;09426 B08448.8;07370 B08448.114;08004 B08448.10;10126 B08448.20;10813 B08448.12;10172 B08448.117;10866 B08448.118;11382 B08448.24;11719 B08448.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (396885) 67108864, degreeTerms% "01579 1;01589 -1;04293 -1;04413 -1;07694 -1;08004 -1;06481 -1;06883 -1;10504 -1;10813 -1;06537 -1;06930 -1;10602 -1;10866 -1;09245 -1;09426 -1;11564 -1;11719 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01589 B08448.0;04293 B08448.119;04413 B08448.2;06481 B08448.3;06883 B08448.4;06537 B08448.5;06930 B08448.6;09245 B08448.7;09426 B08448.8;07694 B08448.9;08004 B08448.10;10504 B08448.11;10813 B08448.12;10602 B08448.13;10866 B08448.118;11564 B08448.15;11719 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (536923) 67108864, degreeTerms% "01579 1;01580 -1;07172 -1;07370 -1;07694 -1;08004 -1;09878 -1;10126 -1;10504 -1;10813 -1;09962 -1;10172 -1;10602 -1;10866 -1;11157 -1;11382 -1;11564 -1;11719 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01580 B08448.0;07172 B08448.17;07370 B08448.114;07694 B08448.9;08004 B08448.10;09878 B08448.19;10126 B08448.20;10504 B08448.11;10813 B08448.12;09962 B08448.21;10172 B08448.117;10602 B08448.13;10866 B08448.118;11157 B08448.23;11382 B08448.24;11564 B08448.15;11719 B08448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (42821) 4194304, degreeTerms% "01579 1;01585 -1;05242 -1;05720 -1;06481 -1;06883 -1;09878 -1;10126 -1;10504 -1;10813 -1;08365 -1;08501 -1;09245 -1;09426 -1;11157 -1;11382 -1;11564 -1;11719 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01585 B08448.0;05242 B08448.25;05720 B08448.112;06481 B08448.3;06883 B08448.4;08365 B08448.27;08501 B08448.28;09245 B08448.7;09426 B08448.8;09878 B08448.19;10126 B08448.20;10504 B08448.11;10813 B08448.12;11157 B08448.23;11382 B08448.24;11564 B08448.15;11719 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (969079) 67108864, degreeTerms% "01579 1;01582 -1;05333 -1;05774 -1;06537 -1;06930 -1;09962 -1;10172 -1;10602 -1;10866 -1;08365 -1;08501 -1;09245 -1;09426 -1;11157 -1;11382 -1;11564 -1;11719 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01582 B08448.0;05333 B08448.29;05774 B08448.113;06537 B08448.5;06930 B08448.6;08365 B08448.27;08501 B08448.28;09245 B08448.7;09426 B08448.8;09962 B08448.21;10172 B08448.117;10602 B08448.13;10866 B08448.118;11157 B08448.23;11382 B08448.24;11564 B08448.15;11719 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-193323) 67108864, degreeTerms% "07168 1;07174 -1;16805 -1;17476 -1;19429 -1;20088 -1;19917 -1;20260 -1;23562 -1;23755 -1;24521 -1;25104 -1;26579 -1;28223 -1;27657 -1;28734 -1;32297 -1;32810 -1;24534 -1;25111 -1;26589 -1;28231 -1;27671 -1;28750 -1;32305 -1;32819 -1;34689 -1;34766 -1;34889 -1;35187 -1;34987 -1;35243 -1;35336 -1;35448 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07174 B08448.31;16805 B08448.32;17476 B08448.33;19429 B08448.34;20088 B08448.35;19917 B08448.36;20260 B08448.37;23562 B08448.38;23755 B08448.39;24521 B08448.120;25104 B08448.41;26579 B08448.42;28223 B08448.43;27657 B08448.44;28734 B08448.45;32297 B08448.46;32810 B08448.47;24534 B08448.121;25111 B08448.49;26589 B08448.50;28231 B08448.51;27671 B08448.52;28750 B08448.53;32305 B08448.54;32819 B08448.55;34689 B08448.56;34766 B08448.57;34889 B08448.58;35187 B08448.59;34987 B08448.60;35243 B08448.61;35336 B08448.62;35448 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3117551) 67108864, degreeTerms% "07168 1;07173 -1;17042 -1;17476 -1;19460 -1;20088 -1;20129 -1;20260 -1;23680 -1;23755 -1;24724 -1;25104 -1;26634 -1;28223 -1;28492 -1;28734 -1;32666 -1;32810 -1;24738 -1;25111 -1;26644 -1;28231 -1;28508 -1;28750 -1;32675 -1;32819 -1;34732 -1;34766 -1;35156 -1;35187 -1;35212 -1;35243 -1;35387 -1;35448 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07173 B08448.31;17042 B08448.64;17476 B08448.33;19460 B08448.65;20088 B08448.35;20129 B08448.66;20260 B08448.37;23680 B08448.67;23755 B08448.39;24724 B08448.68;25104 B08448.41;26634 B08448.69;28223 B08448.43;28492 B08448.70;28734 B08448.45;32666 B08448.71;32810 B08448.47;24738 B08448.72;25111 B08448.49;26644 B08448.73;28231 B08448.51;28508 B08448.74;28750 B08448.53;32675 B08448.75;32819 B08448.55;34732 B08448.76;34766 B08448.57;35156 B08448.77;35187 B08448.59;35212 B08448.78;35243 B08448.61;35387 B08448.79;35448 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-524347) 16777216, degreeTerms% "07168 1;07172 -1;17747 -1;19429 -1;19460 -1;20088 -1;23514 -1;23562 -1;23680 -1;23755 -1;22734 -1;26579 -1;26634 -1;28223 -1;32176 -1;32297 -1;32666 -1;32810 -1;22752 -1;26589 -1;26644 -1;28231 -1;32184 -1;32305 -1;32675 -1;32819 -1;30504 -1;34889 -1;35156 -1;35187 -1;35285 -1;35336 -1;35387 -1;35448 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07172 B08448.31;17747 B08448.80;19429 B08448.34;19460 B08448.65;20088 B08448.35;23514 B08448.81;23562 B08448.38;23680 B08448.67;23755 B08448.39;22734 B08448.82;26579 B08448.42;26634 B08448.69;28223 B08448.43;32176 B08448.83;32297 B08448.46;32666 B08448.71;32810 B08448.47;22752 B08448.84;26589 B08448.50;26644 B08448.73;28231 B08448.51;32184 B08448.85;32305 B08448.54;32675 B08448.75;32819 B08448.55;30504 B08448.86;34889 B08448.58;35156 B08448.77;35187 B08448.59;35285 B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-663981) 33554432, degreeTerms% "07168 1;07171 -1;19398 -1;19917 -1;20129 -1;20260 -1;23514 -1;23562 -1;23680 -1;23755 -1;27524 -1;27657 -1;28492 -1;28734 -1;32176 -1;32297 -1;32666 -1;32810 -1;27532 -1;27671 -1;28508 -1;28750 -1;32184 -1;32305 -1;32675 -1;32819 -1;34945 -1;34987 -1;35212 -1;35243 -1;35285 -1;35336 -1;35387 -1;35448 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07171 B08448.31;19398 B08448.88;19917 B08448.36;20129 B08448.66;20260 B08448.37;23514 B08448.81;23562 B08448.38;23680 B08448.67;23755 B08448.39;27524 B08448.89;27657 B08448.44;28492 B08448.70;28734 B08448.45;32176 B08448.83;32297 B08448.46;32666 B08448.71;32810 B08448.47;27532 B08448.90;27671 B08448.52;28508 B08448.74;28750 B08448.53;32184 B08448.85;32305 B08448.54;32675 B08448.75;32819 B08448.55;34945 B08448.91;34987 B08448.60;35212 B08448.78;35243 B08448.61;35285 B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (18225) 8388608, degreeTerms% "07168 1;07170 -1;21823 -1;24521 -1;24724 -1;25104 -1;22734 -1;26579 -1;26634 -1;28223 -1;27524 -1;27657 -1;28492 -1;28734 -1;32176 -1;32297 -1;32666 -1;32810 -1;28075 -1;34689 -1;34732 -1;34766 -1;30504 -1;34889 -1;35156 -1;35187 -1;34945 -1;34987 -1;35212 -1;35243 -1;35285 -1;35336 -1;35387 -1;35448 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07170 B08448.31;21823 B08448.92;24521 B08448.120;24724 B08448.68;25104 B08448.41;22734 B08448.82;26579 B08448.42;26634 B08448.69;28223 B08448.43;27524 B08448.89;27657 B08448.44;28492 B08448.70;28734 B08448.45;32176 B08448.83;32297 B08448.46;32666 B08448.71;32810 B08448.47;28075 B08448.93;34689 B08448.56;34732 B08448.76;34766 B08448.57;30504 B08448.86;34889 B08448.58;35156 B08448.77;35187 B08448.59;34945 B08448.91;34987 B08448.60;35212 B08448.78;35243 B08448.61;35285 B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (804281) 33554432, degreeTerms% "07168 1;07169 -1;21856 -1;24534 -1;24738 -1;25111 -1;22752 -1;26589 -1;26644 -1;28231 -1;27532 -1;27671 -1;28508 -1;28750 -1;32184 -1;32305 -1;32675 -1;32819 -1;28075 -1;34689 -1;34732 -1;34766 -1;30504 -1;34889 -1;35156 -1;35187 -1;34945 -1;34987 -1;35212 -1;35243 -1;35285 -1;35336 -1;35387 -1;35448 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07169 B08448.31;21856 B08448.94;24534 B08448.121;24738 B08448.72;25111 B08448.49;22752 B08448.84;26589 B08448.50;26644 B08448.73;28231 B08448.51;27532 B08448.90;27671 B08448.52;28508 B08448.74;28750 B08448.53;32184 B08448.85;32305 B08448.54;32675 B08448.75;32819 B08448.55;28075 B08448.93;34689 B08448.56;34732 B08448.76;34766 B08448.57;30504 B08448.86;34889 B08448.58;35156 B08448.77;35187 B08448.59;34945 B08448.91;34987 B08448.60;35212 B08448.78;35243 B08448.61;35285 B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-17726011) 67108864, degreeTerms% "00664 1;00670 -1;01614 -1;01826 -1;02918 -1;03437 -1;02973 -1;03432 -1;03597 -1;03753 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00670 B08448.96;01614 B08448.127;01826 B08448.97;02973 B08448.105;03432 B08448.99;02918 B08448.126;03437 B08448.128;03597 B08448.129;03753 B08448.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4267193) 67108864, degreeTerms% "00664 1;00674 -1;01609 -1;01826 -1;02964 -1;03437 -1;02909 -1;03432 -1;03585 -1;03753 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00674 B08448.96;01609 B08448.0;01826 B08448.97;02909 B08448.98;03432 B08448.99;02964 B08448.100;03437 B08448.128;03585 B08448.102;03753 B08448.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7635841) 16777216, degreeTerms% "00664 1;00665 -1;02138 -1;02918 -1;02964 -1;03437 -1;03166 -1;03597 -1;03585 -1;03753 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00665 B08448.96;02138 B08448.130;02964 B08448.100;02918 B08448.126;03437 B08448.128;03166 B08448.109;03585 B08448.102;03597 B08448.129;03753 B08448.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08496
end
