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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07488
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-375207) 16777216, degreeTerms% "06515 1;06519 -1;18420 -1;18690 -1;19482 -1;19691 -1;22774 -1;23041 -1;23298 -1;23391 -1;25803 -1;25933 -1;26674 -1;26939 -1;30541 -1;30605 -1;31041 -1;31117 -1;27749 -1;28398 -1;27920 -1;29067 -1;31429 -1;31492 -1;31793 -1;31868 -1;33183 -1;33261 -1;33854 -1;33909 -1;34084 -1;34175 -1;34266 -1;34371 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06519 B07488.0;18420 B07488.1;18690 B07488.2;19482 B07488.3;19691 B07488.4;22774 B07488.5;23041 B07488.6;23298 B07488.7;23391 B07488.8;25803 B07488.9;25933 B07488.10;26674 B07488.11;26939 B07488.12;30541 B07488.13;30605 B07488.14;31041 B07488.15;31117 B07488.16;27749 B07488.17;28398 B07488.18;27920 B07488.19;29067 B07488.20;31429 B07488.21;31492 B07488.22;31793 B07488.23;31868 B07488.24;33183 B07488.25;33261 B07488.26;33854 B07488.27;33909 B07488.28;34084 B07488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6834999) 67108864, degreeTerms% "06515 1;06518 -1;18530 -1;18764 -1;19570 -1;19779 -1;22774 -1;23041 -1;23298 -1;23391 -1;26173 -1;26339 -1;27023 -1;27152 -1;30541 -1;30605 -1;31041 -1;31117 -1;28498 -1;28619 -1;29159 -1;29303 -1;31429 -1;31492 -1;31793 -1;31868 -1;33396 -1;33474 -1;33955 -1;34006 -1;34084 -1;34175 -1;34266 -1;34371 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06518 B07488.0;18530 B07488.33;18764 B07488.34;19570 B07488.35;19779 B07488.36;22774 B07488.5;23041 B07488.6;23298 B07488.7;23391 B07488.8;26173 B07488.37;26339 B07488.38;27023 B07488.39;27152 B07488.40;30541 B07488.13;30605 B07488.14;31041 B07488.15;31117 B07488.16;28498 B07488.41;28619 B07488.42;29159 B07488.43;29303 B07488.44;31429 B07488.21;31492 B07488.22;31793 B07488.23;31868 B07488.24;33396 B07488.45;33474 B07488.46;33955 B07488.47;34006 B07488.48;34084 B07488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1534639) 67108864, degreeTerms% "06515 1;06517 -1;21861 -1;22275 -1;24245 -1;24383 -1;25803 -1;25933 -1;26674 -1;26939 -1;26173 -1;26339 -1;27023 -1;27152 -1;30541 -1;30605 -1;31041 -1;31117 -1;32230 -1;32296 -1;32730 -1;32808 -1;33183 -1;33261 -1;33854 -1;33909 -1;33396 -1;33474 -1;33955 -1;34006 -1;34084 -1;34175 -1;34266 -1;34371 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06517 B07488.0;21861 B07488.49;22275 B07488.50;24245 B07488.51;24383 B07488.52;25803 B07488.9;25933 B07488.10;26674 B07488.11;26939 B07488.12;26173 B07488.37;26339 B07488.38;27023 B07488.39;27152 B07488.40;30541 B07488.13;30605 B07488.14;31041 B07488.15;31117 B07488.16;32230 B07488.53;32296 B07488.54;32730 B07488.55;32808 B07488.56;33183 B07488.25;33261 B07488.26;33854 B07488.27;33909 B07488.28;33396 B07488.45;33474 B07488.46;33955 B07488.47;34006 B07488.48;34084 B07488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1807333) 67108864, degreeTerms% "06515 1;06516 -1;24743 -1;25204 -1;24977 -1;25417 -1;27749 -1;28398 -1;27920 -1;29067 -1;28498 -1;28619 -1;29159 -1;29303 -1;31429 -1;31492 -1;31793 -1;31868 -1;32230 -1;32296 -1;32730 -1;32808 -1;33183 -1;33261 -1;33854 -1;33909 -1;33396 -1;33474 -1;33955 -1;34006 -1;34084 -1;34175 -1;34266 -1;34371 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06516 B07488.0;24743 B07488.57;25204 B07488.58;24977 B07488.59;25417 B07488.60;27749 B07488.17;28398 B07488.18;27920 B07488.19;29067 B07488.20;28498 B07488.41;28619 B07488.42;29159 B07488.43;29303 B07488.44;31429 B07488.21;31492 B07488.22;31793 B07488.23;31868 B07488.24;32230 B07488.53;32296 B07488.54;32730 B07488.55;32808 B07488.56;33183 B07488.25;33261 B07488.26;33854 B07488.27;33909 B07488.28;33396 B07488.45;33474 B07488.46;33955 B07488.47;34006 B07488.48;34084 B07488.29;34175 B07488.30;34266 B07488.31;34371 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-162747) 16777216, degreeTerms% "02909 1;02912 -1;06528 -1;07941 -1;10244 -1;10791 -1;10599 -1;11379 -1;13699 -1;14148 -1;12631 -1;13180 -1;13653 -1;14099 -1;14804 -1;15006 -1;15193 -1;15355 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02912 B07488.61;06528 B07488.62;07941 B07488.63;10244 B07488.64;10791 B07488.65;12631 B07488.66;13180 B07488.67;13653 B07488.68;14099 B07488.69;10599 B07488.70;11379 B07488.71;13699 B07488.72;14148 B07488.73;14804 B07488.74;15006 B07488.75;15193 B07488.76;15355 B07488.77"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (613641) 67108864, degreeTerms% "02909 1;02921 -1;05737 -1;07941 -1;07908 -1;10791 -1;10136 -1;11379 -1;13218 -1;14148 -1;10101 -1;13180 -1;11297 -1;14099 -1;14628 -1;15006 -1;14950 -1;15355 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02921 B07488.61;05737 B07488.78;07908 B07488.79;07941 B07488.63;10791 B07488.65;10101 B07488.80;11297 B07488.81;13180 B07488.67;14099 B07488.69;10136 B07488.82;13218 B07488.83;11379 B07488.71;14148 B07488.73;14628 B07488.84;14950 B07488.85;15006 B07488.75;15355 B07488.77"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (322817) 67108864, degreeTerms% "02909 1;02916 -1;06456 -1;10244 -1;07908 -1;10791 -1;12669 -1;13699 -1;13218 -1;14148 -1;10463 -1;13653 -1;11297 -1;14099 -1;14714 -1;15193 -1;14950 -1;15355 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02916 B07488.61;06456 B07488.86;07908 B07488.79;10244 B07488.64;10791 B07488.65;10463 B07488.87;11297 B07488.81;13653 B07488.68;14099 B07488.69;12669 B07488.88;13218 B07488.83;13699 B07488.72;14148 B07488.73;14714 B07488.89;14950 B07488.85;15193 B07488.76;15355 B07488.77"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (220195) 67108864, degreeTerms% "02909 1;02910 -1;08863 -1;10599 -1;10136 -1;11379 -1;12669 -1;13699 -1;13218 -1;14148 -1;13547 -1;14804 -1;14628 -1;15006 -1;14714 -1;15193 -1;14950 -1;15355 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02910 B07488.61;08863 B07488.90;10136 B07488.82;12669 B07488.88;13218 B07488.83;10599 B07488.70;11379 B07488.71;13699 B07488.72;14148 B07488.73;13547 B07488.91;14628 B07488.84;14714 B07488.89;14950 B07488.85;14804 B07488.74;15006 B07488.75;15193 B07488.76;15355 B07488.77"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02909 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-711811) 33554432, degreeTerms% "02909 1;02911 -1;08729 -1;12631 -1;10101 -1;13180 -1;10463 -1;13653 -1;11297 -1;14099 -1;13547 -1;14804 -1;14628 -1;15006 -1;14714 -1;15193 -1;14950 -1;15355 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02911 B07488.61;08729 B07488.92;10101 B07488.80;10463 B07488.87;11297 B07488.81;12631 B07488.66;13180 B07488.67;13653 B07488.68;14099 B07488.69;13547 B07488.91;14628 B07488.84;14714 B07488.89;14950 B07488.85;14804 B07488.74;15006 B07488.75;15193 B07488.76;15355 B07488.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-68245) 16777216, degreeTerms% "06522 1;06528 -1;16596 -1;17370 -1;18691 -1;19692 -1;18766 -1;19781 -1;23042 -1;23392 -1;22278 -1;24384 -1;25934 -1;26940 -1;26342 -1;27155 -1;30606 -1;31119 -1;25218 -1;25405 -1;28406 -1;29053 -1;28628 -1;29314 -1;31496 -1;31873 -1;32299 -1;32812 -1;33265 -1;33912 -1;33479 -1;34010 -1;34176 -1;34372 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06528 B07488.0;16596 B07488.93;17370 B07488.94;18691 B07488.2;19692 B07488.4;18766 B07488.34;19781 B07488.36;23042 B07488.6;23392 B07488.8;22278 B07488.50;24384 B07488.52;25934 B07488.10;26940 B07488.12;26342 B07488.38;27155 B07488.40;30606 B07488.14;31119 B07488.16;25218 B07488.58;25405 B07488.95;28406 B07488.18;29053 B07488.96;28628 B07488.42;29314 B07488.44;31496 B07488.97;31873 B07488.98;32299 B07488.54;32812 B07488.56;33265 B07488.26;33912 B07488.28;33479 B07488.46;34010 B07488.48;34176 B07488.30;34372 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-250589) 33554432, degreeTerms% "06522 1;06527 -1;16983 -1;17370 -1;19483 -1;19692 -1;19572 -1;19781 -1;23299 -1;23392 -1;24247 -1;24384 -1;26675 -1;26940 -1;27027 -1;27155 -1;31043 -1;31119 -1;24947 -1;25405 -1;27885 -1;29053 -1;29170 -1;29314 -1;31804 -1;31873 -1;32734 -1;32812 -1;33857 -1;33912 -1;33959 -1;34010 -1;34267 -1;34372 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06527 B07488.0;16983 B07488.99;17370 B07488.94;19483 B07488.3;19692 B07488.4;19572 B07488.35;19781 B07488.36;23299 B07488.7;23392 B07488.8;24247 B07488.51;24384 B07488.52;26675 B07488.11;26940 B07488.12;27027 B07488.39;27155 B07488.40;31043 B07488.15;31119 B07488.16;24947 B07488.59;25405 B07488.95;27885 B07488.19;29053 B07488.96;29170 B07488.43;29314 B07488.44;31804 B07488.23;31873 B07488.98;32734 B07488.55;32812 B07488.56;33857 B07488.27;33912 B07488.28;33959 B07488.47;34010 B07488.48;34267 B07488.31;34372 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-12077) 67108864, degreeTerms% "06522 1;06526 -1;18415 -1;18691 -1;19483 -1;19692 -1;22775 -1;23042 -1;23299 -1;23392 -1;25804 -1;25934 -1;26675 -1;26940 -1;30542 -1;30606 -1;31043 -1;31119 -1;27734 -1;28406 -1;27885 -1;29053 -1;31438 -1;31496 -1;31804 -1;31873 -1;33187 -1;33265 -1;33857 -1;33912 -1;34085 -1;34176 -1;34267 -1;34372 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06526 B07488.0;18415 B07488.100;18691 B07488.2;19483 B07488.3;19692 B07488.4;22775 B07488.5;23042 B07488.6;23299 B07488.7;23392 B07488.8;25804 B07488.9;25934 B07488.10;26675 B07488.11;26940 B07488.12;30542 B07488.13;30606 B07488.14;31043 B07488.15;31119 B07488.16;27734 B07488.101;28406 B07488.18;27885 B07488.19;29053 B07488.96;31438 B07488.21;31496 B07488.97;31804 B07488.23;31873 B07488.98;33187 B07488.25;33265 B07488.26;33857 B07488.27;33912 B07488.28;34085 B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-764333) 33554432, degreeTerms% "06522 1;06525 -1;18534 -1;18766 -1;19572 -1;19781 -1;22775 -1;23042 -1;23299 -1;23392 -1;26178 -1;26342 -1;27027 -1;27155 -1;30542 -1;30606 -1;31043 -1;31119 -1;28507 -1;28628 -1;29170 -1;29314 -1;31438 -1;31496 -1;31804 -1;31873 -1;33401 -1;33479 -1;33959 -1;34010 -1;34085 -1;34176 -1;34267 -1;34372 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06525 B07488.0;18534 B07488.33;18766 B07488.34;19572 B07488.35;19781 B07488.36;22775 B07488.5;23042 B07488.6;23299 B07488.7;23392 B07488.8;26178 B07488.37;26342 B07488.38;27027 B07488.39;27155 B07488.40;30542 B07488.13;30606 B07488.14;31043 B07488.15;31119 B07488.16;28507 B07488.41;28628 B07488.42;29170 B07488.43;29314 B07488.44;31438 B07488.21;31496 B07488.97;31804 B07488.23;31873 B07488.98;33401 B07488.45;33479 B07488.46;33959 B07488.47;34010 B07488.48;34085 B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (100945) 67108864, degreeTerms% "06522 1;06524 -1;21864 -1;22278 -1;24247 -1;24384 -1;25804 -1;25934 -1;26675 -1;26940 -1;26178 -1;26342 -1;27027 -1;27155 -1;30542 -1;30606 -1;31043 -1;31119 -1;32233 -1;32299 -1;32734 -1;32812 -1;33187 -1;33265 -1;33857 -1;33912 -1;33401 -1;33479 -1;33959 -1;34010 -1;34085 -1;34176 -1;34267 -1;34372 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06524 B07488.0;21864 B07488.49;22278 B07488.50;24247 B07488.51;24384 B07488.52;25804 B07488.9;25934 B07488.10;26675 B07488.11;26940 B07488.12;26178 B07488.37;26342 B07488.38;27027 B07488.39;27155 B07488.40;30542 B07488.13;30606 B07488.14;31043 B07488.15;31119 B07488.16;32233 B07488.53;32299 B07488.54;32734 B07488.55;32812 B07488.56;33187 B07488.25;33265 B07488.26;33857 B07488.27;33912 B07488.28;33401 B07488.45;33479 B07488.46;33959 B07488.47;34010 B07488.48;34085 B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06522 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-153261) 8388608, degreeTerms% "06522 1;06523 -1;24725 -1;25218 -1;24947 -1;25405 -1;27734 -1;28406 -1;27885 -1;29053 -1;28507 -1;28628 -1;29170 -1;29314 -1;31438 -1;31496 -1;31804 -1;31873 -1;32233 -1;32299 -1;32734 -1;32812 -1;33187 -1;33265 -1;33857 -1;33912 -1;33401 -1;33479 -1;33959 -1;34010 -1;34085 -1;34176 -1;34267 -1;34372 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06523 B07488.0;24725 B07488.57;25218 B07488.58;24947 B07488.59;25405 B07488.95;27734 B07488.101;28406 B07488.18;27885 B07488.19;29053 B07488.96;28507 B07488.41;28628 B07488.42;29170 B07488.43;29314 B07488.44;31438 B07488.21;31496 B07488.97;31804 B07488.23;31873 B07488.98;32233 B07488.53;32299 B07488.54;32734 B07488.55;32812 B07488.56;33187 B07488.25;33265 B07488.26;33857 B07488.27;33912 B07488.28;33401 B07488.45;33479 B07488.46;33959 B07488.47;34010 B07488.48;34085 B07488.29;34176 B07488.30;34267 B07488.31;34372 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-159961) 4194304, degreeTerms% "02989 1;02993 -1;06535 -1;07973 -1;10269 -1;10856 -1;10592 -1;11331 -1;13746 -1;14194 -1;12638 -1;13310 -1;13792 -1;14238 -1;14757 -1;14993 -1;15230 -1;15392 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02993 B07488.61;06535 B07488.86;07973 B07488.79;10269 B07488.102;10856 B07488.65;10592 B07488.87;11331 B07488.81;13746 B07488.103;14194 B07488.69;12638 B07488.104;13310 B07488.83;13792 B07488.72;14238 B07488.73;14757 B07488.105;14993 B07488.85;15230 B07488.76;15392 B07488.77"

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

end EN.Certificate.ReplayDegreeRows.Rows07488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (91921) 8388608, degreeTerms% "02989 1;02998 -1;05771 -1;07973 -1;08019 -1;10856 -1;10109 -1;11331 -1;13265 -1;14194 -1;10153 -1;13310 -1;11417 -1;14238 -1;14624 -1;14993 -1;15042 -1;15392 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02998 B07488.61;05771 B07488.78;07973 B07488.79;08019 B07488.63;10856 B07488.65;10109 B07488.106;11331 B07488.81;13265 B07488.67;14194 B07488.69;10153 B07488.107;13310 B07488.83;11417 B07488.71;14238 B07488.73;14624 B07488.108;14993 B07488.85;15042 B07488.109;15392 B07488.77"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1018197) 67108864, degreeTerms% "02989 1;02992 -1;06645 -1;10269 -1;08019 -1;10856 -1;12694 -1;13746 -1;13265 -1;14194 -1;10694 -1;13792 -1;11417 -1;14238 -1;14853 -1;15230 -1;15042 -1;15392 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02992 B07488.61;06645 B07488.62;08019 B07488.63;10269 B07488.102;10856 B07488.65;12694 B07488.66;13265 B07488.67;13746 B07488.103;14194 B07488.69;10694 B07488.70;11417 B07488.71;13792 B07488.72;14238 B07488.73;14853 B07488.74;15042 B07488.109;15230 B07488.76;15392 B07488.77"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-53781) 33554432, degreeTerms% "02989 1;02991 -1;08709 -1;10592 -1;10109 -1;11331 -1;12694 -1;13746 -1;13265 -1;14194 -1;13487 -1;14757 -1;14624 -1;14993 -1;14853 -1;15230 -1;15042 -1;15392 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02991 B07488.61;08709 B07488.92;10109 B07488.106;10592 B07488.87;11331 B07488.81;12694 B07488.66;13265 B07488.67;13746 B07488.103;14194 B07488.69;13487 B07488.91;14624 B07488.108;14757 B07488.105;14993 B07488.85;14853 B07488.74;15042 B07488.109;15230 B07488.76;15392 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02989 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5573507) 67108864, degreeTerms% "02989 1;02990 -1;08743 -1;12638 -1;10153 -1;13310 -1;10694 -1;13792 -1;11417 -1;14238 -1;13487 -1;14757 -1;14624 -1;14993 -1;14853 -1;15230 -1;15042 -1;15392 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02990 B07488.61;08743 B07488.90;10153 B07488.107;12638 B07488.104;13310 B07488.83;10694 B07488.70;11417 B07488.71;13792 B07488.72;14238 B07488.73;13487 B07488.91;14624 B07488.108;14757 B07488.105;14993 B07488.85;14853 B07488.74;15042 B07488.109;15230 B07488.76;15392 B07488.77"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-455193) 16777216, degreeTerms% "06529 1;06535 -1;16597 -1;17371 -1;18694 -1;19694 -1;18765 -1;19780 -1;23043 -1;23393 -1;22279 -1;24387 -1;25938 -1;26943 -1;26340 -1;27154 -1;30607 -1;31120 -1;25219 -1;25419 -1;28407 -1;29069 -1;28627 -1;29313 -1;31497 -1;31874 -1;32300 -1;32813 -1;33266 -1;33913 -1;33478 -1;34009 -1;34177 -1;34373 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06535 B07488.0;16597 B07488.93;17371 B07488.94;18694 B07488.2;19694 B07488.4;18765 B07488.34;19780 B07488.36;23043 B07488.6;23393 B07488.8;22279 B07488.50;24387 B07488.52;25938 B07488.10;26943 B07488.12;26340 B07488.38;27154 B07488.40;30607 B07488.14;31120 B07488.16;25219 B07488.58;25419 B07488.95;28407 B07488.18;29069 B07488.96;28627 B07488.42;29313 B07488.44;31497 B07488.97;31874 B07488.98;32300 B07488.54;32813 B07488.56;33266 B07488.26;33913 B07488.28;33478 B07488.46;34009 B07488.48;34177 B07488.30;34373 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-46263) 8388608, degreeTerms% "06529 1;06534 -1;16990 -1;17371 -1;19484 -1;19694 -1;19571 -1;19780 -1;23300 -1;23393 -1;24248 -1;24387 -1;26678 -1;26943 -1;27024 -1;27154 -1;31044 -1;31120 -1;24962 -1;25419 -1;27902 -1;29069 -1;29169 -1;29313 -1;31805 -1;31874 -1;32735 -1;32813 -1;33858 -1;33913 -1;33958 -1;34009 -1;34268 -1;34373 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06534 B07488.0;16990 B07488.99;17371 B07488.94;19484 B07488.3;19694 B07488.4;19571 B07488.35;19780 B07488.36;23300 B07488.7;23393 B07488.8;24248 B07488.51;24387 B07488.52;26678 B07488.11;26943 B07488.12;27024 B07488.39;27154 B07488.40;31044 B07488.15;31120 B07488.16;24962 B07488.59;25419 B07488.95;27902 B07488.19;29069 B07488.96;29169 B07488.43;29313 B07488.44;31805 B07488.23;31874 B07488.98;32735 B07488.55;32813 B07488.56;33858 B07488.27;33913 B07488.28;33958 B07488.47;34009 B07488.48;34268 B07488.31;34373 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (94729) 33554432, degreeTerms% "06529 1;06533 -1;18423 -1;18694 -1;19484 -1;19694 -1;22776 -1;23043 -1;23300 -1;23393 -1;25808 -1;25938 -1;26678 -1;26943 -1;30543 -1;30607 -1;31044 -1;31120 -1;27740 -1;28407 -1;27902 -1;29069 -1;31439 -1;31497 -1;31805 -1;31874 -1;33188 -1;33266 -1;33858 -1;33913 -1;34086 -1;34177 -1;34268 -1;34373 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06533 B07488.0;18423 B07488.1;18694 B07488.2;19484 B07488.3;19694 B07488.4;22776 B07488.5;23043 B07488.6;23300 B07488.7;23393 B07488.8;25808 B07488.9;25938 B07488.10;26678 B07488.11;26943 B07488.12;30543 B07488.13;30607 B07488.14;31044 B07488.15;31120 B07488.16;27740 B07488.17;28407 B07488.18;27902 B07488.19;29069 B07488.96;31439 B07488.21;31497 B07488.97;31805 B07488.23;31874 B07488.98;33188 B07488.25;33266 B07488.26;33858 B07488.27;33913 B07488.28;34086 B07488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-315921) 67108864, degreeTerms% "06529 1;06532 -1;18531 -1;18765 -1;19571 -1;19780 -1;22776 -1;23043 -1;23300 -1;23393 -1;26174 -1;26340 -1;27024 -1;27154 -1;30543 -1;30607 -1;31044 -1;31120 -1;28506 -1;28627 -1;29169 -1;29313 -1;31439 -1;31497 -1;31805 -1;31874 -1;33400 -1;33478 -1;33958 -1;34009 -1;34086 -1;34177 -1;34268 -1;34373 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06532 B07488.0;18531 B07488.33;18765 B07488.34;19571 B07488.35;19780 B07488.36;22776 B07488.5;23043 B07488.6;23300 B07488.7;23393 B07488.8;26174 B07488.37;26340 B07488.38;27024 B07488.39;27154 B07488.40;30543 B07488.13;30607 B07488.14;31044 B07488.15;31120 B07488.16;28506 B07488.41;28627 B07488.42;29169 B07488.43;29313 B07488.44;31439 B07488.21;31497 B07488.97;31805 B07488.23;31874 B07488.98;33400 B07488.45;33478 B07488.46;33958 B07488.47;34009 B07488.48;34086 B07488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (846213) 67108864, degreeTerms% "06529 1;06531 -1;21865 -1;22279 -1;24248 -1;24387 -1;25808 -1;25938 -1;26678 -1;26943 -1;26174 -1;26340 -1;27024 -1;27154 -1;30543 -1;30607 -1;31044 -1;31120 -1;32234 -1;32300 -1;32735 -1;32813 -1;33188 -1;33266 -1;33858 -1;33913 -1;33400 -1;33478 -1;33958 -1;34009 -1;34086 -1;34177 -1;34268 -1;34373 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06531 B07488.0;21865 B07488.49;22279 B07488.50;24248 B07488.51;24387 B07488.52;25808 B07488.9;25938 B07488.10;26678 B07488.11;26943 B07488.12;26174 B07488.37;26340 B07488.38;27024 B07488.39;27154 B07488.40;30543 B07488.13;30607 B07488.14;31044 B07488.15;31120 B07488.16;32234 B07488.53;32300 B07488.54;32735 B07488.55;32813 B07488.56;33188 B07488.25;33266 B07488.26;33858 B07488.27;33913 B07488.28;33400 B07488.45;33478 B07488.46;33958 B07488.47;34009 B07488.48;34086 B07488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06529 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-238791) 67108864, degreeTerms% "06529 1;06530 -1;24732 -1;25219 -1;24962 -1;25419 -1;27740 -1;28407 -1;27902 -1;29069 -1;28506 -1;28627 -1;29169 -1;29313 -1;31439 -1;31497 -1;31805 -1;31874 -1;32234 -1;32300 -1;32735 -1;32813 -1;33188 -1;33266 -1;33858 -1;33913 -1;33400 -1;33478 -1;33958 -1;34009 -1;34086 -1;34177 -1;34268 -1;34373 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06530 B07488.0;24732 B07488.57;25219 B07488.58;24962 B07488.59;25419 B07488.95;27740 B07488.17;28407 B07488.18;27902 B07488.19;29069 B07488.96;28506 B07488.41;28627 B07488.42;29169 B07488.43;29313 B07488.44;31439 B07488.21;31497 B07488.97;31805 B07488.23;31874 B07488.98;32234 B07488.53;32300 B07488.54;32735 B07488.55;32813 B07488.56;33188 B07488.25;33266 B07488.26;33858 B07488.27;33913 B07488.28;33400 B07488.45;33478 B07488.46;33958 B07488.47;34009 B07488.48;34086 B07488.29;34177 B07488.30;34268 B07488.31;34373 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-52397) 4194304, degreeTerms% "03006 1;03009 -1;06542 -1;08006 -1;10274 -1;10869 -1;10606 -1;11412 -1;13780 -1;14226 -1;12620 -1;13271 -1;13759 -1;14206 -1;14800 -1;15038 -1;15236 -1;15398 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03009 B07488.61;06542 B07488.62;08006 B07488.63;10274 B07488.102;10869 B07488.65;12620 B07488.110;13271 B07488.67;13759 B07488.103;14206 B07488.69;10606 B07488.70;11412 B07488.71;13780 B07488.72;14226 B07488.73;14800 B07488.111;15038 B07488.109;15236 B07488.76;15398 B07488.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-985235) 67108864, degreeTerms% "03006 1;03018 -1;05777 -1;08006 -1;07978 -1;10869 -1;10175 -1;11412 -1;13304 -1;14226 -1;10087 -1;13271 -1;11336 -1;14206 -1;14617 -1;15038 -1;15011 -1;15398 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03018 B07488.61;05777 B07488.78;07978 B07488.79;08006 B07488.63;10869 B07488.65;10087 B07488.106;11336 B07488.81;13271 B07488.67;14206 B07488.69;10175 B07488.107;13304 B07488.83;11412 B07488.71;14226 B07488.73;14617 B07488.108;15011 B07488.85;15038 B07488.109;15398 B07488.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-497701) 67108864, degreeTerms% "03006 1;03013 -1;06631 -1;10274 -1;07978 -1;10869 -1;12722 -1;13780 -1;13304 -1;14226 -1;10645 -1;13759 -1;11336 -1;14206 -1;14775 -1;15236 -1;15011 -1;15398 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03013 B07488.61;06631 B07488.86;07978 B07488.79;10274 B07488.102;10869 B07488.65;10645 B07488.87;11336 B07488.81;13759 B07488.103;14206 B07488.69;12722 B07488.88;13304 B07488.83;13780 B07488.72;14226 B07488.73;14775 B07488.105;15011 B07488.85;15236 B07488.76;15398 B07488.77"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-192779) 16777216, degreeTerms% "03006 1;03007 -1;08884 -1;10606 -1;10175 -1;11412 -1;12722 -1;13780 -1;13304 -1;14226 -1;13467 -1;14800 -1;14617 -1;15038 -1;14775 -1;15236 -1;15011 -1;15398 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03007 B07488.61;08884 B07488.90;10175 B07488.107;12722 B07488.88;13304 B07488.83;10606 B07488.70;11412 B07488.71;13780 B07488.72;14226 B07488.73;13467 B07488.91;14617 B07488.108;14775 B07488.105;15011 B07488.85;14800 B07488.111;15038 B07488.109;15236 B07488.76;15398 B07488.77"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03006 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-764917) 67108864, degreeTerms% "03006 1;03008 -1;08666 -1;12620 -1;10087 -1;13271 -1;10645 -1;13759 -1;11336 -1;14206 -1;13467 -1;14800 -1;14617 -1;15038 -1;14775 -1;15236 -1;15011 -1;15398 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03008 B07488.61;08666 B07488.92;10087 B07488.106;10645 B07488.87;11336 B07488.81;12620 B07488.110;13271 B07488.67;13759 B07488.103;14206 B07488.69;13467 B07488.91;14617 B07488.108;14775 B07488.105;15011 B07488.85;14800 B07488.111;15038 B07488.109;15236 B07488.76;15398 B07488.77"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1117019) 33554432, degreeTerms% "06536 1;06542 -1;16598 -1;17372 -1;18695 -1;19695 -1;18767 -1;19782 -1;23044 -1;23394 -1;22276 -1;24385 -1;25937 -1;26942 -1;26341 -1;27156 -1;30608 -1;31121 -1;25220 -1;25423 -1;28408 -1;29074 -1;28629 -1;29315 -1;31498 -1;31875 -1;32301 -1;32814 -1;33267 -1;33914 -1;33480 -1;34011 -1;34178 -1;34374 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06542 B07488.0;16598 B07488.93;17372 B07488.94;18695 B07488.2;19695 B07488.4;18767 B07488.34;19782 B07488.36;23044 B07488.6;23394 B07488.8;22276 B07488.50;24385 B07488.52;25937 B07488.10;26942 B07488.12;26341 B07488.38;27156 B07488.40;30608 B07488.14;31121 B07488.16;25220 B07488.58;25423 B07488.60;28408 B07488.18;29074 B07488.20;28629 B07488.42;29315 B07488.44;31498 B07488.97;31875 B07488.98;32301 B07488.54;32814 B07488.56;33267 B07488.26;33914 B07488.28;33480 B07488.46;34011 B07488.48;34178 B07488.30;34374 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1026967) 67108864, degreeTerms% "06536 1;06541 -1;16996 -1;17372 -1;19485 -1;19695 -1;19574 -1;19782 -1;23301 -1;23394 -1;24246 -1;24385 -1;26677 -1;26942 -1;27026 -1;27156 -1;31045 -1;31121 -1;24968 -1;25423 -1;27909 -1;29074 -1;29171 -1;29315 -1;31806 -1;31875 -1;32736 -1;32814 -1;33859 -1;33914 -1;33960 -1;34011 -1;34269 -1;34374 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06541 B07488.0;16996 B07488.99;17372 B07488.94;19485 B07488.3;19695 B07488.4;19574 B07488.35;19782 B07488.36;23301 B07488.7;23394 B07488.8;24246 B07488.51;24385 B07488.52;26677 B07488.11;26942 B07488.12;27026 B07488.39;27156 B07488.40;31045 B07488.15;31121 B07488.16;24968 B07488.59;25423 B07488.60;27909 B07488.19;29074 B07488.20;29171 B07488.43;29315 B07488.44;31806 B07488.23;31875 B07488.98;32736 B07488.55;32814 B07488.56;33859 B07488.27;33914 B07488.28;33960 B07488.47;34011 B07488.48;34269 B07488.31;34374 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (34209) 33554432, degreeTerms% "06536 1;06540 -1;18424 -1;18695 -1;19485 -1;19695 -1;22777 -1;23044 -1;23301 -1;23394 -1;25807 -1;25937 -1;26677 -1;26942 -1;30544 -1;30608 -1;31045 -1;31121 -1;27742 -1;28408 -1;27909 -1;29074 -1;31440 -1;31498 -1;31806 -1;31875 -1;33189 -1;33267 -1;33859 -1;33914 -1;34087 -1;34178 -1;34269 -1;34374 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06540 B07488.0;18424 B07488.1;18695 B07488.2;19485 B07488.3;19695 B07488.4;22777 B07488.5;23044 B07488.6;23301 B07488.7;23394 B07488.8;25807 B07488.9;25937 B07488.10;26677 B07488.11;26942 B07488.12;30544 B07488.13;30608 B07488.14;31045 B07488.15;31121 B07488.16;27742 B07488.101;28408 B07488.18;27909 B07488.19;29074 B07488.20;31440 B07488.21;31498 B07488.97;31806 B07488.23;31875 B07488.98;33189 B07488.25;33267 B07488.26;33859 B07488.27;33914 B07488.28;34087 B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-27363) 2097152, degreeTerms% "06536 1;06539 -1;18535 -1;18767 -1;19574 -1;19782 -1;22777 -1;23044 -1;23301 -1;23394 -1;26177 -1;26341 -1;27026 -1;27156 -1;30544 -1;30608 -1;31045 -1;31121 -1;28508 -1;28629 -1;29171 -1;29315 -1;31440 -1;31498 -1;31806 -1;31875 -1;33402 -1;33480 -1;33960 -1;34011 -1;34087 -1;34178 -1;34269 -1;34374 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06539 B07488.0;18535 B07488.33;18767 B07488.34;19574 B07488.35;19782 B07488.36;22777 B07488.5;23044 B07488.6;23301 B07488.7;23394 B07488.8;26177 B07488.37;26341 B07488.38;27026 B07488.39;27156 B07488.40;30544 B07488.13;30608 B07488.14;31045 B07488.15;31121 B07488.16;28508 B07488.41;28629 B07488.42;29171 B07488.43;29315 B07488.44;31440 B07488.21;31498 B07488.97;31806 B07488.23;31875 B07488.98;33402 B07488.45;33480 B07488.46;33960 B07488.47;34011 B07488.48;34087 B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (4771) 4194304, degreeTerms% "06536 1;06538 -1;21862 -1;22276 -1;24246 -1;24385 -1;25807 -1;25937 -1;26677 -1;26942 -1;26177 -1;26341 -1;27026 -1;27156 -1;30544 -1;30608 -1;31045 -1;31121 -1;32235 -1;32301 -1;32736 -1;32814 -1;33189 -1;33267 -1;33859 -1;33914 -1;33402 -1;33480 -1;33960 -1;34011 -1;34087 -1;34178 -1;34269 -1;34374 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06538 B07488.0;21862 B07488.49;22276 B07488.50;24246 B07488.51;24385 B07488.52;25807 B07488.9;25937 B07488.10;26677 B07488.11;26942 B07488.12;26177 B07488.37;26341 B07488.38;27026 B07488.39;27156 B07488.40;30544 B07488.13;30608 B07488.14;31045 B07488.15;31121 B07488.16;32235 B07488.53;32301 B07488.54;32736 B07488.55;32814 B07488.56;33189 B07488.25;33267 B07488.26;33859 B07488.27;33914 B07488.28;33402 B07488.45;33480 B07488.46;33960 B07488.47;34011 B07488.48;34087 B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06536 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1214635) 67108864, degreeTerms% "06536 1;06537 -1;24738 -1;25220 -1;24968 -1;25423 -1;27742 -1;28408 -1;27909 -1;29074 -1;28508 -1;28629 -1;29171 -1;29315 -1;31440 -1;31498 -1;31806 -1;31875 -1;32235 -1;32301 -1;32736 -1;32814 -1;33189 -1;33267 -1;33859 -1;33914 -1;33402 -1;33480 -1;33960 -1;34011 -1;34087 -1;34178 -1;34269 -1;34374 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06537 B07488.0;24738 B07488.57;25220 B07488.58;24968 B07488.59;25423 B07488.60;27742 B07488.101;28408 B07488.18;27909 B07488.19;29074 B07488.20;28508 B07488.41;28629 B07488.42;29171 B07488.43;29315 B07488.44;31440 B07488.21;31498 B07488.97;31806 B07488.23;31875 B07488.98;32235 B07488.53;32301 B07488.54;32736 B07488.55;32814 B07488.56;33189 B07488.25;33267 B07488.26;33859 B07488.27;33914 B07488.28;33402 B07488.45;33480 B07488.46;33960 B07488.47;34011 B07488.48;34087 B07488.29;34178 B07488.30;34269 B07488.31;34374 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5684617) 67108864, degreeTerms% "03080 1;03083 -1;06549 -1;08059 -1;10263 -1;10927 -1;10613 -1;11466 -1;13787 -1;14299 -1;12645 -1;13354 -1;13785 -1;14298 -1;14818 -1;15119 -1;15258 -1;15420 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03083 B07488.61;06549 B07488.62;08059 B07488.63;10263 B07488.112;10927 B07488.65;12645 B07488.110;13354 B07488.67;13785 B07488.68;14298 B07488.69;10613 B07488.70;11466 B07488.71;13787 B07488.113;14299 B07488.73;14818 B07488.111;15119 B07488.109;15258 B07488.76;15420 B07488.77"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2564917) 67108864, degreeTerms% "03080 1;03087 -1;05819 -1;08059 -1;08058 -1;10927 -1;10201 -1;11466 -1;13355 -1;14299 -1;10200 -1;13354 -1;11464 -1;14298 -1;14646 -1;15119 -1;15116 -1;15420 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03087 B07488.61;05819 B07488.78;08058 B07488.79;08059 B07488.63;10927 B07488.65;10200 B07488.106;11464 B07488.81;13354 B07488.67;14298 B07488.69;10201 B07488.107;13355 B07488.83;11466 B07488.71;14299 B07488.73;14646 B07488.108;15116 B07488.85;15119 B07488.109;15420 B07488.77"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1159489) 67108864, degreeTerms% "03080 1;03084 -1;06547 -1;10263 -1;08058 -1;10927 -1;12642 -1;13787 -1;13355 -1;14299 -1;10610 -1;13785 -1;11464 -1;14298 -1;14813 -1;15258 -1;15116 -1;15420 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03084 B07488.114;06547 B07488.86;08058 B07488.79;10263 B07488.112;10927 B07488.65;10610 B07488.87;11464 B07488.81;13785 B07488.68;14298 B07488.69;12642 B07488.104;13355 B07488.83;13787 B07488.113;14299 B07488.73;14813 B07488.89;15116 B07488.85;15258 B07488.76;15420 B07488.77"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1639921) 67108864, degreeTerms% "03080 1;03081 -1;08758 -1;10613 -1;10201 -1;11466 -1;12642 -1;13787 -1;13355 -1;14299 -1;13535 -1;14818 -1;14646 -1;15119 -1;14813 -1;15258 -1;15116 -1;15420 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03081 B07488.61;08758 B07488.90;10201 B07488.107;12642 B07488.104;13355 B07488.83;10613 B07488.70;11466 B07488.71;13787 B07488.113;14299 B07488.73;13535 B07488.91;14646 B07488.108;14813 B07488.89;15116 B07488.85;14818 B07488.111;15119 B07488.109;15258 B07488.76;15420 B07488.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03080 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-10041111) 67108864, degreeTerms% "03080 1;03082 -1;08757 -1;12645 -1;10200 -1;13354 -1;10610 -1;13785 -1;11464 -1;14298 -1;13535 -1;14818 -1;14646 -1;15119 -1;14813 -1;15258 -1;15116 -1;15420 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03082 B07488.61;08757 B07488.92;10200 B07488.106;10610 B07488.87;11464 B07488.81;12645 B07488.110;13354 B07488.67;13785 B07488.68;14298 B07488.69;13535 B07488.91;14646 B07488.108;14813 B07488.89;15116 B07488.85;14818 B07488.111;15119 B07488.109;15258 B07488.76;15420 B07488.77"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4163363) 67108864, degreeTerms% "06543 1;06549 -1;16599 -1;17374 -1;18692 -1;19697 -1;18768 -1;19783 -1;23045 -1;23396 -1;22280 -1;24388 -1;25936 -1;26945 -1;26344 -1;27159 -1;30609 -1;31122 -1;25222 -1;25425 -1;28411 -1;29077 -1;28632 -1;29318 -1;31499 -1;31876 -1;32302 -1;32815 -1;33268 -1;33915 -1;33481 -1;34012 -1;34179 -1;34375 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06549 B07488.0;16599 B07488.93;17374 B07488.94;18692 B07488.2;19697 B07488.4;18768 B07488.34;19783 B07488.36;23045 B07488.6;23396 B07488.8;22280 B07488.50;24388 B07488.52;25936 B07488.10;26945 B07488.12;26344 B07488.38;27159 B07488.40;30609 B07488.14;31122 B07488.16;25222 B07488.58;25425 B07488.60;28411 B07488.18;29077 B07488.20;28632 B07488.42;29318 B07488.44;31499 B07488.97;31876 B07488.98;32302 B07488.54;32815 B07488.56;33268 B07488.26;33915 B07488.28;33481 B07488.46;34012 B07488.48;34179 B07488.30;34375 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-911855) 33554432, degreeTerms% "06543 1;06548 -1;17010 -1;17374 -1;19486 -1;19697 -1;19575 -1;19783 -1;23302 -1;23396 -1;24251 -1;24388 -1;26680 -1;26945 -1;27029 -1;27159 -1;31049 -1;31122 -1;24981 -1;25425 -1;27926 -1;29077 -1;29174 -1;29318 -1;31810 -1;31876 -1;32737 -1;32815 -1;33860 -1;33915 -1;33961 -1;34012 -1;34270 -1;34375 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06548 B07488.0;17010 B07488.99;17374 B07488.94;19486 B07488.3;19697 B07488.4;19575 B07488.35;19783 B07488.36;23302 B07488.7;23396 B07488.8;24251 B07488.51;24388 B07488.52;26680 B07488.11;26945 B07488.12;27029 B07488.39;27159 B07488.40;31049 B07488.15;31122 B07488.16;24981 B07488.59;25425 B07488.60;27926 B07488.19;29077 B07488.20;29174 B07488.43;29318 B07488.44;31810 B07488.23;31876 B07488.98;32737 B07488.55;32815 B07488.56;33860 B07488.27;33915 B07488.28;33961 B07488.47;34012 B07488.48;34270 B07488.31;34375 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (496703) 33554432, degreeTerms% "06543 1;06547 -1;18421 -1;18692 -1;19486 -1;19697 -1;22778 -1;23045 -1;23302 -1;23396 -1;25806 -1;25936 -1;26680 -1;26945 -1;30548 -1;30609 -1;31049 -1;31122 -1;27754 -1;28411 -1;27926 -1;29077 -1;31444 -1;31499 -1;31810 -1;31876 -1;33190 -1;33268 -1;33860 -1;33915 -1;34088 -1;34179 -1;34270 -1;34375 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06547 B07488.0;18421 B07488.1;18692 B07488.2;19486 B07488.3;19697 B07488.4;22778 B07488.5;23045 B07488.6;23302 B07488.7;23396 B07488.8;25806 B07488.9;25936 B07488.10;26680 B07488.11;26945 B07488.12;30548 B07488.13;30609 B07488.14;31049 B07488.15;31122 B07488.16;27754 B07488.17;28411 B07488.18;27926 B07488.19;29077 B07488.20;31444 B07488.21;31499 B07488.97;31810 B07488.23;31876 B07488.98;33190 B07488.25;33268 B07488.26;33860 B07488.27;33915 B07488.28;34088 B07488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-411909) 33554432, degreeTerms% "06543 1;06546 -1;18532 -1;18768 -1;19575 -1;19783 -1;22778 -1;23045 -1;23302 -1;23396 -1;26176 -1;26344 -1;27029 -1;27159 -1;30548 -1;30609 -1;31049 -1;31122 -1;28511 -1;28632 -1;29174 -1;29318 -1;31444 -1;31499 -1;31810 -1;31876 -1;33403 -1;33481 -1;33961 -1;34012 -1;34088 -1;34179 -1;34270 -1;34375 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06546 B07488.0;18532 B07488.33;18768 B07488.34;19575 B07488.35;19783 B07488.36;22778 B07488.5;23045 B07488.6;23302 B07488.7;23396 B07488.8;26176 B07488.37;26344 B07488.38;27029 B07488.39;27159 B07488.40;30548 B07488.13;30609 B07488.14;31049 B07488.15;31122 B07488.16;28511 B07488.41;28632 B07488.42;29174 B07488.43;29318 B07488.44;31444 B07488.21;31499 B07488.97;31810 B07488.23;31876 B07488.98;33403 B07488.45;33481 B07488.46;33961 B07488.47;34012 B07488.48;34088 B07488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1385637) 67108864, degreeTerms% "06543 1;06545 -1;21866 -1;22280 -1;24251 -1;24388 -1;25806 -1;25936 -1;26680 -1;26945 -1;26176 -1;26344 -1;27029 -1;27159 -1;30548 -1;30609 -1;31049 -1;31122 -1;32236 -1;32302 -1;32737 -1;32815 -1;33190 -1;33268 -1;33860 -1;33915 -1;33403 -1;33481 -1;33961 -1;34012 -1;34088 -1;34179 -1;34270 -1;34375 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06545 B07488.0;21866 B07488.49;22280 B07488.50;24251 B07488.51;24388 B07488.52;25806 B07488.9;25936 B07488.10;26680 B07488.11;26945 B07488.12;26176 B07488.37;26344 B07488.38;27029 B07488.39;27159 B07488.40;30548 B07488.13;30609 B07488.14;31049 B07488.15;31122 B07488.16;32236 B07488.53;32302 B07488.54;32737 B07488.55;32815 B07488.56;33190 B07488.25;33268 B07488.26;33860 B07488.27;33915 B07488.28;33403 B07488.45;33481 B07488.46;33961 B07488.47;34012 B07488.48;34088 B07488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06543 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1175541) 67108864, degreeTerms% "06543 1;06544 -1;24752 -1;25222 -1;24981 -1;25425 -1;27754 -1;28411 -1;27926 -1;29077 -1;28511 -1;28632 -1;29174 -1;29318 -1;31444 -1;31499 -1;31810 -1;31876 -1;32236 -1;32302 -1;32737 -1;32815 -1;33190 -1;33268 -1;33860 -1;33915 -1;33403 -1;33481 -1;33961 -1;34012 -1;34088 -1;34179 -1;34270 -1;34375 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06544 B07488.0;24752 B07488.57;25222 B07488.58;24981 B07488.59;25425 B07488.60;27754 B07488.17;28411 B07488.18;27926 B07488.19;29077 B07488.20;28511 B07488.41;28632 B07488.42;29174 B07488.43;29318 B07488.44;31444 B07488.21;31499 B07488.97;31810 B07488.23;31876 B07488.98;32236 B07488.53;32302 B07488.54;32737 B07488.55;32815 B07488.56;33190 B07488.25;33268 B07488.26;33860 B07488.27;33915 B07488.28;33403 B07488.45;33481 B07488.46;33961 B07488.47;34012 B07488.48;34088 B07488.29;34179 B07488.30;34270 B07488.31;34375 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows07520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-425613) 16777216, degreeTerms% "06550 1;06556 -1;16600 -1;17375 -1;18696 -1;19698 -1;18770 -1;19784 -1;23048 -1;23397 -1;22305 -1;24390 -1;25940 -1;26947 -1;26354 -1;27160 -1;30610 -1;31123 -1;25201 -1;25416 -1;28397 -1;29066 -1;28618 -1;29302 -1;31491 -1;31867 -1;32303 -1;32816 -1;33269 -1;33916 -1;33482 -1;34013 -1;34180 -1;34376 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06556 B07488.0;16600 B07488.93;17375 B07488.94;18696 B07488.115;19698 B07488.4;18770 B07488.34;19784 B07488.36;23048 B07488.6;23397 B07488.8;22305 B07488.50;24390 B07488.52;25940 B07488.116;26947 B07488.12;26354 B07488.38;27160 B07488.40;30610 B07488.14;31123 B07488.16;25201 B07488.58;25416 B07488.60;28397 B07488.18;29066 B07488.20;28618 B07488.42;29302 B07488.44;31491 B07488.22;31867 B07488.24;32303 B07488.54;32816 B07488.56;33269 B07488.26;33916 B07488.28;33482 B07488.46;34013 B07488.48;34180 B07488.30;34376 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1314841) 67108864, degreeTerms% "06550 1;06555 -1;17011 -1;17375 -1;19487 -1;19698 -1;19577 -1;19784 -1;23304 -1;23397 -1;24252 -1;24390 -1;26682 -1;26947 -1;27031 -1;27160 -1;31050 -1;31123 -1;24976 -1;25416 -1;27919 -1;29066 -1;29158 -1;29302 -1;31792 -1;31867 -1;32738 -1;32816 -1;33861 -1;33916 -1;33962 -1;34013 -1;34271 -1;34376 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06555 B07488.0;17011 B07488.99;17375 B07488.94;19487 B07488.3;19698 B07488.4;19577 B07488.35;19784 B07488.36;23304 B07488.7;23397 B07488.8;24252 B07488.117;24390 B07488.52;26682 B07488.11;26947 B07488.12;27031 B07488.39;27160 B07488.40;31050 B07488.15;31123 B07488.16;24976 B07488.59;25416 B07488.60;27919 B07488.19;29066 B07488.20;29158 B07488.43;29302 B07488.44;31792 B07488.23;31867 B07488.24;32738 B07488.55;32816 B07488.56;33861 B07488.27;33916 B07488.28;33962 B07488.47;34013 B07488.48;34271 B07488.31;34376 B07488.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1451981) 67108864, degreeTerms% "06550 1;06554 -1;18425 -1;18696 -1;19487 -1;19698 -1;22781 -1;23048 -1;23304 -1;23397 -1;25810 -1;25940 -1;26682 -1;26947 -1;30549 -1;30610 -1;31050 -1;31123 -1;27748 -1;28397 -1;27919 -1;29066 -1;31428 -1;31491 -1;31792 -1;31867 -1;33191 -1;33269 -1;33861 -1;33916 -1;34089 -1;34180 -1;34271 -1;34376 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06554 B07488.0;18425 B07488.1;18696 B07488.115;19487 B07488.3;19698 B07488.4;22781 B07488.5;23048 B07488.6;23304 B07488.7;23397 B07488.8;25810 B07488.9;25940 B07488.116;26682 B07488.11;26947 B07488.12;30549 B07488.13;30610 B07488.14;31050 B07488.15;31123 B07488.16;27748 B07488.17;28397 B07488.18;27919 B07488.19;29066 B07488.20;31428 B07488.21;31491 B07488.22;31792 B07488.23;31867 B07488.24;33191 B07488.25;33269 B07488.26;33861 B07488.27;33916 B07488.28;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1425369) 67108864, degreeTerms% "06550 1;06553 -1;18536 -1;18770 -1;19577 -1;19784 -1;22781 -1;23048 -1;23304 -1;23397 -1;26188 -1;26354 -1;27031 -1;27160 -1;30549 -1;30610 -1;31050 -1;31123 -1;28497 -1;28618 -1;29158 -1;29302 -1;31428 -1;31491 -1;31792 -1;31867 -1;33404 -1;33482 -1;33962 -1;34013 -1;34089 -1;34180 -1;34271 -1;34376 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06553 B07488.0;18536 B07488.33;18770 B07488.34;19577 B07488.35;19784 B07488.36;22781 B07488.5;23048 B07488.6;23304 B07488.7;23397 B07488.8;26188 B07488.37;26354 B07488.38;27031 B07488.39;27160 B07488.40;30549 B07488.13;30610 B07488.14;31050 B07488.15;31123 B07488.16;28497 B07488.41;28618 B07488.42;29158 B07488.43;29302 B07488.44;31428 B07488.21;31491 B07488.22;31792 B07488.23;31867 B07488.24;33404 B07488.45;33482 B07488.46;33962 B07488.47;34013 B07488.48;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1038547) 67108864, degreeTerms% "06550 1;06552 -1;21882 -1;22305 -1;24252 -1;24390 -1;25810 -1;25940 -1;26682 -1;26947 -1;26188 -1;26354 -1;27031 -1;27160 -1;30549 -1;30610 -1;31050 -1;31123 -1;32237 -1;32303 -1;32738 -1;32816 -1;33191 -1;33269 -1;33861 -1;33916 -1;33404 -1;33482 -1;33962 -1;34013 -1;34089 -1;34180 -1;34271 -1;34376 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06552 B07488.0;21882 B07488.49;22305 B07488.50;24252 B07488.117;24390 B07488.52;25810 B07488.9;25940 B07488.116;26682 B07488.11;26947 B07488.12;26188 B07488.37;26354 B07488.38;27031 B07488.39;27160 B07488.40;30549 B07488.13;30610 B07488.14;31050 B07488.15;31123 B07488.16;32237 B07488.53;32303 B07488.54;32738 B07488.55;32816 B07488.56;33191 B07488.25;33269 B07488.26;33861 B07488.27;33916 B07488.28;33404 B07488.45;33482 B07488.46;33962 B07488.47;34013 B07488.48;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06550 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1175711) 67108864, degreeTerms% "06550 1;06551 -1;24741 -1;25201 -1;24976 -1;25416 -1;27748 -1;28397 -1;27919 -1;29066 -1;28497 -1;28618 -1;29158 -1;29302 -1;31428 -1;31491 -1;31792 -1;31867 -1;32237 -1;32303 -1;32738 -1;32816 -1;33191 -1;33269 -1;33861 -1;33916 -1;33404 -1;33482 -1;33962 -1;34013 -1;34089 -1;34180 -1;34271 -1;34376 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06551 B07488.0;24741 B07488.57;25201 B07488.58;24976 B07488.59;25416 B07488.60;27748 B07488.17;28397 B07488.18;27919 B07488.19;29066 B07488.20;28497 B07488.41;28618 B07488.42;29158 B07488.43;29302 B07488.44;31428 B07488.21;31491 B07488.22;31792 B07488.23;31867 B07488.24;32237 B07488.53;32303 B07488.54;32738 B07488.55;32816 B07488.56;33191 B07488.25;33269 B07488.26;33861 B07488.27;33916 B07488.28;33404 B07488.45;33482 B07488.46;33962 B07488.47;34013 B07488.48;34089 B07488.29;34180 B07488.30;34271 B07488.31;34376 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (56349) 16777216, degreeTerms% "06557 1;06563 -1;16602 -1;17376 -1;18697 -1;19699 -1;18772 -1;19786 -1;23049 -1;23398 -1;22308 -1;24391 -1;25941 -1;26948 -1;26357 -1;27163 -1;30611 -1;31125 -1;25205 -1;25404 -1;28399 -1;29052 -1;28621 -1;29306 -1;31493 -1;31870 -1;32306 -1;32820 -1;33273 -1;33918 -1;33487 -1;34016 -1;34181 -1;34377 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06563 B07488.0;16602 B07488.93;17376 B07488.94;18697 B07488.115;19699 B07488.4;18772 B07488.34;19786 B07488.36;23049 B07488.6;23398 B07488.8;22308 B07488.50;24391 B07488.52;25941 B07488.116;26948 B07488.12;26357 B07488.38;27163 B07488.40;30611 B07488.14;31125 B07488.16;25205 B07488.58;25404 B07488.95;28399 B07488.18;29052 B07488.96;28621 B07488.42;29306 B07488.44;31493 B07488.22;31870 B07488.24;32306 B07488.54;32820 B07488.56;33273 B07488.26;33918 B07488.28;33487 B07488.46;34016 B07488.48;34181 B07488.30;34377 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-438107) 33554432, degreeTerms% "06557 1;06562 -1;16984 -1;17376 -1;19488 -1;19699 -1;19579 -1;19786 -1;23305 -1;23398 -1;24253 -1;24391 -1;26683 -1;26948 -1;27033 -1;27163 -1;31052 -1;31125 -1;24946 -1;25404 -1;27884 -1;29052 -1;29162 -1;29306 -1;31795 -1;31870 -1;32742 -1;32820 -1;33863 -1;33918 -1;33965 -1;34016 -1;34272 -1;34377 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06562 B07488.0;16984 B07488.99;17376 B07488.94;19488 B07488.3;19699 B07488.4;19579 B07488.35;19786 B07488.36;23305 B07488.7;23398 B07488.8;24253 B07488.117;24391 B07488.52;26683 B07488.11;26948 B07488.12;27033 B07488.118;27163 B07488.40;31052 B07488.15;31125 B07488.16;24946 B07488.59;25404 B07488.95;27884 B07488.19;29052 B07488.96;29162 B07488.43;29306 B07488.44;31795 B07488.23;31870 B07488.24;32742 B07488.55;32820 B07488.56;33863 B07488.27;33918 B07488.28;33965 B07488.47;34016 B07488.48;34272 B07488.31;34377 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (37677) 8388608, degreeTerms% "06557 1;06561 -1;18416 -1;18697 -1;19488 -1;19699 -1;22782 -1;23049 -1;23305 -1;23398 -1;25811 -1;25941 -1;26683 -1;26948 -1;30550 -1;30611 -1;31052 -1;31125 -1;27733 -1;28399 -1;27884 -1;29052 -1;31430 -1;31493 -1;31795 -1;31870 -1;33195 -1;33273 -1;33863 -1;33918 -1;34090 -1;34181 -1;34272 -1;34377 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06561 B07488.0;18416 B07488.100;18697 B07488.115;19488 B07488.3;19699 B07488.4;22782 B07488.5;23049 B07488.6;23305 B07488.7;23398 B07488.8;25811 B07488.9;25941 B07488.116;26683 B07488.11;26948 B07488.12;30550 B07488.13;30611 B07488.14;31052 B07488.15;31125 B07488.16;27733 B07488.101;28399 B07488.18;27884 B07488.19;29052 B07488.96;31430 B07488.21;31493 B07488.22;31795 B07488.23;31870 B07488.24;33195 B07488.25;33273 B07488.26;33863 B07488.27;33918 B07488.28;34090 B07488.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (50407) 67108864, degreeTerms% "06557 1;06560 -1;18540 -1;18772 -1;19579 -1;19786 -1;22782 -1;23049 -1;23305 -1;23398 -1;26193 -1;26357 -1;27033 -1;27163 -1;30550 -1;30611 -1;31052 -1;31125 -1;28500 -1;28621 -1;29162 -1;29306 -1;31430 -1;31493 -1;31795 -1;31870 -1;33409 -1;33487 -1;33965 -1;34016 -1;34090 -1;34181 -1;34272 -1;34377 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06560 B07488.0;18540 B07488.33;18772 B07488.34;19579 B07488.35;19786 B07488.36;22782 B07488.5;23049 B07488.6;23305 B07488.7;23398 B07488.8;26193 B07488.37;26357 B07488.38;27033 B07488.118;27163 B07488.40;30550 B07488.13;30611 B07488.14;31052 B07488.15;31125 B07488.16;28500 B07488.41;28621 B07488.42;29162 B07488.43;29306 B07488.44;31430 B07488.21;31493 B07488.22;31795 B07488.23;31870 B07488.24;33409 B07488.45;33487 B07488.46;33965 B07488.47;34016 B07488.48;34090 B07488.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (264333) 33554432, degreeTerms% "06557 1;06559 -1;21885 -1;22308 -1;24253 -1;24391 -1;25811 -1;25941 -1;26683 -1;26948 -1;26193 -1;26357 -1;27033 -1;27163 -1;30550 -1;30611 -1;31052 -1;31125 -1;32240 -1;32306 -1;32742 -1;32820 -1;33195 -1;33273 -1;33863 -1;33918 -1;33409 -1;33487 -1;33965 -1;34016 -1;34090 -1;34181 -1;34272 -1;34377 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06559 B07488.0;21885 B07488.49;22308 B07488.50;24253 B07488.117;24391 B07488.52;25811 B07488.9;25941 B07488.116;26683 B07488.11;26948 B07488.12;26193 B07488.37;26357 B07488.38;27033 B07488.118;27163 B07488.40;30550 B07488.13;30611 B07488.14;31052 B07488.15;31125 B07488.16;32240 B07488.53;32306 B07488.54;32742 B07488.55;32820 B07488.56;33195 B07488.25;33273 B07488.26;33863 B07488.27;33918 B07488.28;33409 B07488.45;33487 B07488.46;33965 B07488.47;34016 B07488.48;34090 B07488.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06557 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1155679) 67108864, degreeTerms% "06557 1;06558 -1;24723 -1;25205 -1;24946 -1;25404 -1;27733 -1;28399 -1;27884 -1;29052 -1;28500 -1;28621 -1;29162 -1;29306 -1;31430 -1;31493 -1;31795 -1;31870 -1;32240 -1;32306 -1;32742 -1;32820 -1;33195 -1;33273 -1;33863 -1;33918 -1;33409 -1;33487 -1;33965 -1;34016 -1;34090 -1;34181 -1;34272 -1;34377 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06558 B07488.0;24723 B07488.57;25205 B07488.58;24946 B07488.59;25404 B07488.95;27733 B07488.101;28399 B07488.18;27884 B07488.19;29052 B07488.96;28500 B07488.41;28621 B07488.42;29162 B07488.43;29306 B07488.44;31430 B07488.21;31493 B07488.22;31795 B07488.23;31870 B07488.24;32240 B07488.53;32306 B07488.54;32742 B07488.55;32820 B07488.56;33195 B07488.25;33273 B07488.26;33863 B07488.27;33918 B07488.28;33409 B07488.45;33487 B07488.46;33965 B07488.47;34016 B07488.48;34090 B07488.29;34181 B07488.30;34272 B07488.31;34377 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1049659) 67108864, degreeTerms% "06564 1;06570 -1;16603 -1;17377 -1;18698 -1;19701 -1;18771 -1;19785 -1;23050 -1;23399 -1;22309 -1;24393 -1;25943 -1;26951 -1;26355 -1;27162 -1;30612 -1;31126 -1;25206 -1;25418 -1;28400 -1;29068 -1;28620 -1;29305 -1;31494 -1;31871 -1;32307 -1;32821 -1;33274 -1;33919 -1;33486 -1;34015 -1;34182 -1;34378 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06570 B07488.0;16603 B07488.93;17377 B07488.94;18698 B07488.115;19701 B07488.4;18771 B07488.34;19785 B07488.36;23050 B07488.6;23399 B07488.8;22309 B07488.50;24393 B07488.52;25943 B07488.116;26951 B07488.12;26355 B07488.38;27162 B07488.40;30612 B07488.14;31126 B07488.16;25206 B07488.58;25418 B07488.60;28400 B07488.18;29068 B07488.20;28620 B07488.42;29305 B07488.44;31494 B07488.22;31871 B07488.24;32307 B07488.54;32821 B07488.56;33274 B07488.26;33919 B07488.28;33486 B07488.46;34015 B07488.48;34182 B07488.30;34378 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-980229) 67108864, degreeTerms% "06564 1;06569 -1;16991 -1;17377 -1;19489 -1;19701 -1;19578 -1;19785 -1;23306 -1;23399 -1;24254 -1;24393 -1;26686 -1;26951 -1;27032 -1;27162 -1;31053 -1;31126 -1;24961 -1;25418 -1;27901 -1;29068 -1;29161 -1;29305 -1;31796 -1;31871 -1;32743 -1;32821 -1;33864 -1;33919 -1;33964 -1;34015 -1;34273 -1;34378 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06569 B07488.0;16991 B07488.99;17377 B07488.94;19489 B07488.3;19701 B07488.4;19578 B07488.35;19785 B07488.36;23306 B07488.7;23399 B07488.8;24254 B07488.51;24393 B07488.52;26686 B07488.11;26951 B07488.12;27032 B07488.39;27162 B07488.40;31053 B07488.15;31126 B07488.16;24961 B07488.59;25418 B07488.60;27901 B07488.19;29068 B07488.20;29161 B07488.43;29305 B07488.44;31796 B07488.23;31871 B07488.24;32743 B07488.55;32821 B07488.56;33864 B07488.27;33919 B07488.28;33964 B07488.47;34015 B07488.48;34273 B07488.31;34378 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-150025) 67108864, degreeTerms% "06564 1;06568 -1;18427 -1;18698 -1;19489 -1;19701 -1;22783 -1;23050 -1;23306 -1;23399 -1;25815 -1;25943 -1;26686 -1;26951 -1;30551 -1;30612 -1;31053 -1;31126 -1;27739 -1;28400 -1;27901 -1;29068 -1;31431 -1;31494 -1;31796 -1;31871 -1;33196 -1;33274 -1;33864 -1;33919 -1;34091 -1;34182 -1;34273 -1;34378 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06568 B07488.0;18427 B07488.1;18698 B07488.115;19489 B07488.3;19701 B07488.4;22783 B07488.5;23050 B07488.6;23306 B07488.7;23399 B07488.8;25815 B07488.9;25943 B07488.116;26686 B07488.11;26951 B07488.12;30551 B07488.13;30612 B07488.14;31053 B07488.15;31126 B07488.16;27739 B07488.17;28400 B07488.18;27901 B07488.19;29068 B07488.20;31431 B07488.21;31494 B07488.22;31796 B07488.23;31871 B07488.24;33196 B07488.25;33274 B07488.26;33864 B07488.27;33919 B07488.28;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06564 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1713269) 67108864, degreeTerms% "06564 1;06567 -1;18537 -1;18771 -1;19578 -1;19785 -1;22783 -1;23050 -1;23306 -1;23399 -1;26189 -1;26355 -1;27032 -1;27162 -1;30551 -1;30612 -1;31053 -1;31126 -1;28499 -1;28620 -1;29161 -1;29305 -1;31431 -1;31494 -1;31796 -1;31871 -1;33408 -1;33486 -1;33964 -1;34015 -1;34091 -1;34182 -1;34273 -1;34378 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06567 B07488.0;18537 B07488.33;18771 B07488.34;19578 B07488.35;19785 B07488.36;22783 B07488.5;23050 B07488.6;23306 B07488.7;23399 B07488.8;26189 B07488.37;26355 B07488.38;27032 B07488.39;27162 B07488.40;30551 B07488.13;30612 B07488.14;31053 B07488.15;31126 B07488.16;28499 B07488.41;28620 B07488.42;29161 B07488.43;29305 B07488.44;31431 B07488.21;31494 B07488.22;31796 B07488.23;31871 B07488.24;33408 B07488.45;33486 B07488.46;33964 B07488.47;34015 B07488.48;34091 B07488.29;34182 B07488.30;34273 B07488.31;34378 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07536
end
