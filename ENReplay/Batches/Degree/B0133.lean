module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926
public import ENReplay.Keys.P033
public import ENReplay.Keys.P043

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1514557) 33554432, degreeTerms% "00664 1;00667 -1;02134 -1;02973 -1;02909 -1;03432 -1;03166 -1;03597 -1;03585 -1;03753 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00667 B08448.96;02134 B08448.108;02909 B08448.98;02973 B08448.105;03432 B08448.99;03166 B08448.109;03585 B08448.102;03597 B08448.129;03753 B08448.103"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (66037) 33554432, degreeTerms% "01600 1;01615 -1;04175 -1;04419 -1;07376 -1;08011 -1;05734 -1;06897 -1;10133 -1;10820 -1;05760 -1;06923 -1;10165 -1;10859 -1;08508 -1;09433 -1;11389 -1;11726 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01615 B08448.0;04175 B08448.111;04419 B08448.2;05734 B08448.112;06897 B08448.4;05760 B08448.113;06923 B08448.6;08508 B08448.28;09433 B08448.8;07376 B08448.114;08011 B08448.10;10133 B08448.20;10820 B08448.12;10165 B08448.117;10859 B08448.118;11389 B08448.24;11726 B08448.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-636911) 67108864, degreeTerms% "01600 1;01610 -1;04298 -1;04419 -1;07698 -1;08011 -1;06495 -1;06897 -1;10511 -1;10820 -1;06523 -1;06923 -1;10595 -1;10859 -1;09252 -1;09433 -1;11571 -1;11726 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01610 B08448.0;04298 B08448.119;04419 B08448.2;06495 B08448.3;06897 B08448.4;06523 B08448.5;06923 B08448.6;09252 B08448.7;09433 B08448.8;07698 B08448.9;08011 B08448.10;10511 B08448.11;10820 B08448.12;10595 B08448.13;10859 B08448.118;11571 B08448.15;11726 B08448.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3916977) 67108864, degreeTerms% "01600 1;01601 -1;07179 -1;07376 -1;07698 -1;08011 -1;09885 -1;10133 -1;10511 -1;10820 -1;09955 -1;10165 -1;10595 -1;10859 -1;11164 -1;11389 -1;11571 -1;11726 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01601 B08448.0;07179 B08448.17;07376 B08448.114;07698 B08448.9;08011 B08448.10;09885 B08448.19;10133 B08448.20;10511 B08448.11;10820 B08448.12;09955 B08448.21;10165 B08448.117;10595 B08448.13;10859 B08448.118;11164 B08448.23;11389 B08448.24;11571 B08448.15;11726 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-218865) 33554432, degreeTerms% "01600 1;01606 -1;05256 -1;05734 -1;06495 -1;06897 -1;09885 -1;10133 -1;10511 -1;10820 -1;08379 -1;08508 -1;09252 -1;09433 -1;11164 -1;11389 -1;11571 -1;11726 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01606 B08448.0;05256 B08448.25;05734 B08448.112;06495 B08448.3;06897 B08448.4;08379 B08448.27;08508 B08448.28;09252 B08448.7;09433 B08448.8;09885 B08448.19;10133 B08448.20;10511 B08448.11;10820 B08448.12;11164 B08448.23;11389 B08448.24;11571 B08448.15;11726 B08448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (38713) 67108864, degreeTerms% "01600 1;01603 -1;05319 -1;05760 -1;06523 -1;06923 -1;09955 -1;10165 -1;10595 -1;10859 -1;08379 -1;08508 -1;09252 -1;09433 -1;11164 -1;11389 -1;11571 -1;11726 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01603 B08448.0;05319 B08448.29;05760 B08448.113;06523 B08448.5;06923 B08448.6;08379 B08448.27;08508 B08448.28;09252 B08448.7;09433 B08448.8;09955 B08448.21;10165 B08448.117;10595 B08448.13;10859 B08448.118;11164 B08448.23;11389 B08448.24;11571 B08448.15;11726 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-266495) 33554432, degreeTerms% "07175 1;07181 -1;16806 -1;17477 -1;19430 -1;20089 -1;19918 -1;20261 -1;23563 -1;23756 -1;24523 -1;25106 -1;26580 -1;28224 -1;27658 -1;28735 -1;32298 -1;32811 -1;24532 -1;25110 -1;26588 -1;28230 -1;27670 -1;28749 -1;32304 -1;32818 -1;34690 -1;34767 -1;34890 -1;35188 -1;34988 -1;35244 -1;35337 -1;35449 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07181 B08448.31;16806 B08448.32;17477 B08448.33;19430 B08448.34;20089 B08448.35;19918 B08448.36;20261 B08448.37;23563 B08448.38;23756 B08448.39;24523 B08448.120;25106 B08448.41;26580 B08448.42;28224 B08448.43;27658 B08448.44;28735 B08448.45;32298 B08448.46;32811 B08448.47;24532 B08448.121;25110 B08448.49;26588 B08448.50;28230 B08448.51;27670 B08448.52;28749 B08448.53;32304 B08448.54;32818 B08448.55;34690 B08448.56;34767 B08448.57;34890 B08448.58;35188 B08448.59;34988 B08448.60;35244 B08448.61;35337 B08448.62;35449 B08448.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-469453) 33554432, degreeTerms% "07175 1;07180 -1;17043 -1;17477 -1;19461 -1;20089 -1;20130 -1;20261 -1;23681 -1;23756 -1;24737 -1;25106 -1;26643 -1;28224 -1;28493 -1;28735 -1;32667 -1;32811 -1;24725 -1;25110 -1;26635 -1;28230 -1;28507 -1;28749 -1;32674 -1;32818 -1;34733 -1;34767 -1;35157 -1;35188 -1;35213 -1;35244 -1;35388 -1;35449 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07180 B08448.31;17043 B08448.131;17477 B08448.33;19461 B08448.132;20089 B08448.35;20130 B08448.66;20261 B08448.37;23681 B08448.67;23756 B08448.39;24737 B08448.68;25106 B08448.41;26643 B08448.69;28224 B08448.43;28493 B08448.70;28735 B08448.45;32667 B08448.71;32811 B08448.47;24725 B08448.72;25110 B08448.49;26635 B08448.73;28230 B08448.51;28507 B08448.74;28749 B08448.53;32674 B08448.75;32818 B08448.55;34733 B08448.76;34767 B08448.57;35157 B08448.77;35188 B08448.59;35213 B08448.78;35244 B08448.61;35388 B08448.79;35449 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2419021) 67108864, degreeTerms% "07175 1;07179 -1;17748 -1;19430 -1;19461 -1;20089 -1;23515 -1;23563 -1;23681 -1;23756 -1;22738 -1;26580 -1;26643 -1;28224 -1;32177 -1;32298 -1;32667 -1;32811 -1;22742 -1;26588 -1;26635 -1;28230 -1;32183 -1;32304 -1;32674 -1;32818 -1;30507 -1;34890 -1;35157 -1;35188 -1;35286 -1;35337 -1;35388 -1;35449 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07179 B08448.31;17748 B08448.80;19430 B08448.34;19461 B08448.132;20089 B08448.35;23515 B08448.81;23563 B08448.38;23681 B08448.67;23756 B08448.39;22738 B08448.82;26580 B08448.42;26643 B08448.69;28224 B08448.43;32177 B08448.83;32298 B08448.46;32667 B08448.71;32811 B08448.47;22742 B08448.84;26588 B08448.50;26635 B08448.73;28230 B08448.51;32183 B08448.85;32304 B08448.54;32674 B08448.75;32818 B08448.55;30507 B08448.86;34890 B08448.58;35157 B08448.77;35188 B08448.59;35286 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5457909) 67108864, degreeTerms% "07175 1;07178 -1;19399 -1;19918 -1;20130 -1;20261 -1;23515 -1;23563 -1;23681 -1;23756 -1;27525 -1;27658 -1;28493 -1;28735 -1;32177 -1;32298 -1;32667 -1;32811 -1;27531 -1;27670 -1;28507 -1;28749 -1;32183 -1;32304 -1;32674 -1;32818 -1;34946 -1;34988 -1;35213 -1;35244 -1;35286 -1;35337 -1;35388 -1;35449 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07178 B08448.31;19399 B08448.88;19918 B08448.36;20130 B08448.66;20261 B08448.37;23515 B08448.81;23563 B08448.38;23681 B08448.67;23756 B08448.39;27525 B08448.89;27658 B08448.44;28493 B08448.70;28735 B08448.45;32177 B08448.83;32298 B08448.46;32667 B08448.71;32811 B08448.47;27531 B08448.90;27670 B08448.52;28507 B08448.74;28749 B08448.53;32183 B08448.85;32304 B08448.54;32674 B08448.75;32818 B08448.55;34946 B08448.91;34988 B08448.60;35213 B08448.78;35244 B08448.61;35286 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (217795) 33554432, degreeTerms% "07175 1;07177 -1;21829 -1;24523 -1;24737 -1;25106 -1;22738 -1;26580 -1;26643 -1;28224 -1;27525 -1;27658 -1;28493 -1;28735 -1;32177 -1;32298 -1;32667 -1;32811 -1;28078 -1;34690 -1;34733 -1;34767 -1;30507 -1;34890 -1;35157 -1;35188 -1;34946 -1;34988 -1;35213 -1;35244 -1;35286 -1;35337 -1;35388 -1;35449 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07177 B08448.31;21829 B08448.92;24523 B08448.120;24737 B08448.68;25106 B08448.41;22738 B08448.82;26580 B08448.42;26643 B08448.69;28224 B08448.43;27525 B08448.89;27658 B08448.44;28493 B08448.70;28735 B08448.45;32177 B08448.83;32298 B08448.46;32667 B08448.71;32811 B08448.47;28078 B08448.93;34690 B08448.56;34733 B08448.76;34767 B08448.57;30507 B08448.86;34890 B08448.58;35157 B08448.77;35188 B08448.59;34946 B08448.91;34988 B08448.60;35213 B08448.78;35244 B08448.61;35286 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1485201) 67108864, degreeTerms% "07175 1;07176 -1;21835 -1;24532 -1;24725 -1;25110 -1;22742 -1;26588 -1;26635 -1;28230 -1;27531 -1;27670 -1;28507 -1;28749 -1;32183 -1;32304 -1;32674 -1;32818 -1;28078 -1;34690 -1;34733 -1;34767 -1;30507 -1;34890 -1;35157 -1;35188 -1;34946 -1;34988 -1;35213 -1;35244 -1;35286 -1;35337 -1;35388 -1;35449 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07176 B08448.31;21835 B08448.94;24532 B08448.121;24725 B08448.72;25110 B08448.49;22742 B08448.84;26588 B08448.50;26635 B08448.73;28230 B08448.51;27531 B08448.90;27670 B08448.52;28507 B08448.74;28749 B08448.53;32183 B08448.85;32304 B08448.54;32674 B08448.75;32818 B08448.55;28078 B08448.93;34690 B08448.56;34733 B08448.76;34767 B08448.57;30507 B08448.86;34890 B08448.58;35157 B08448.77;35188 B08448.59;34946 B08448.91;34988 B08448.60;35213 B08448.78;35244 B08448.61;35286 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-526361) 8388608, degreeTerms% "07182 1;07188 -1;16807 -1;17478 -1;19419 -1;20091 -1;19919 -1;20263 -1;23565 -1;23759 -1;24524 -1;25107 -1;26563 -1;28226 -1;27660 -1;28737 -1;32302 -1;32815 -1;24535 -1;25112 -1;26565 -1;28233 -1;27673 -1;28752 -1;32309 -1;32823 -1;34691 -1;34768 -1;34891 -1;35189 -1;34989 -1;35245 -1;35338 -1;35450 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07188 B08448.31;16807 B08448.32;17478 B08448.33;19419 B08448.34;20091 B08448.35;19919 B08448.36;20263 B08448.37;23565 B08448.38;23759 B08448.39;24524 B08448.120;25107 B08448.41;26563 B08448.42;28226 B08448.43;27660 B08448.44;28737 B08448.45;32302 B08448.46;32815 B08448.47;24535 B08448.121;25112 B08448.49;26565 B08448.50;28233 B08448.51;27673 B08448.52;28752 B08448.53;32309 B08448.54;32823 B08448.55;34691 B08448.56;34768 B08448.57;34891 B08448.58;35189 B08448.59;34989 B08448.60;35245 B08448.61;35338 B08448.62;35450 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1715305) 67108864, degreeTerms% "07182 1;07187 -1;17054 -1;17478 -1;19452 -1;20091 -1;20132 -1;20263 -1;23684 -1;23759 -1;24748 -1;25107 -1;26621 -1;28226 -1;28495 -1;28737 -1;32671 -1;32815 -1;24751 -1;25112 -1;26622 -1;28233 -1;28510 -1;28752 -1;32679 -1;32823 -1;34736 -1;34768 -1;35158 -1;35189 -1;35214 -1;35245 -1;35389 -1;35450 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07187 B08448.31;17054 B08448.64;17478 B08448.33;19452 B08448.65;20091 B08448.35;20132 B08448.66;20263 B08448.37;23684 B08448.67;23759 B08448.39;24748 B08448.68;25107 B08448.41;26621 B08448.69;28226 B08448.43;28495 B08448.70;28737 B08448.45;32671 B08448.71;32815 B08448.47;24751 B08448.72;25112 B08448.49;26622 B08448.73;28233 B08448.51;28510 B08448.74;28752 B08448.53;32679 B08448.75;32823 B08448.55;34736 B08448.76;34768 B08448.57;35158 B08448.77;35189 B08448.59;35214 B08448.78;35245 B08448.61;35389 B08448.79;35450 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (272769) 33554432, degreeTerms% "07182 1;07186 -1;17740 -1;19419 -1;19452 -1;20091 -1;23516 -1;23565 -1;23684 -1;23759 -1;22727 -1;26563 -1;26621 -1;28226 -1;32181 -1;32302 -1;32671 -1;32815 -1;22731 -1;26565 -1;26622 -1;28233 -1;32188 -1;32309 -1;32679 -1;32823 -1;30499 -1;34891 -1;35158 -1;35189 -1;35287 -1;35338 -1;35389 -1;35450 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07186 B08448.31;17740 B08448.80;19419 B08448.34;19452 B08448.65;20091 B08448.35;23516 B08448.81;23565 B08448.38;23684 B08448.67;23759 B08448.39;22727 B08448.82;26563 B08448.42;26621 B08448.69;28226 B08448.43;32181 B08448.83;32302 B08448.46;32671 B08448.71;32815 B08448.47;22731 B08448.84;26565 B08448.50;26622 B08448.73;28233 B08448.51;32188 B08448.85;32309 B08448.54;32679 B08448.75;32823 B08448.55;30499 B08448.86;34891 B08448.58;35158 B08448.77;35189 B08448.59;35287 B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3147949) 33554432, degreeTerms% "07182 1;07185 -1;19383 -1;19919 -1;20132 -1;20263 -1;23516 -1;23565 -1;23684 -1;23759 -1;27523 -1;27660 -1;28495 -1;28737 -1;32181 -1;32302 -1;32671 -1;32815 -1;27530 -1;27673 -1;28510 -1;28752 -1;32188 -1;32309 -1;32679 -1;32823 -1;34947 -1;34989 -1;35214 -1;35245 -1;35287 -1;35338 -1;35389 -1;35450 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07185 B08448.31;19383 B08448.88;19919 B08448.36;20132 B08448.66;20263 B08448.37;23516 B08448.81;23565 B08448.38;23684 B08448.67;23759 B08448.39;27523 B08448.89;27660 B08448.44;28495 B08448.70;28737 B08448.45;32181 B08448.83;32302 B08448.46;32671 B08448.71;32815 B08448.47;27530 B08448.90;27673 B08448.52;28510 B08448.74;28752 B08448.53;32188 B08448.85;32309 B08448.54;32679 B08448.75;32823 B08448.55;34947 B08448.91;34989 B08448.60;35214 B08448.78;35245 B08448.61;35287 B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-833917) 67108864, degreeTerms% "07182 1;07184 -1;21826 -1;24524 -1;24748 -1;25107 -1;22727 -1;26563 -1;26621 -1;28226 -1;27523 -1;27660 -1;28495 -1;28737 -1;32181 -1;32302 -1;32671 -1;32815 -1;28081 -1;34691 -1;34736 -1;34768 -1;30499 -1;34891 -1;35158 -1;35189 -1;34947 -1;34989 -1;35214 -1;35245 -1;35287 -1;35338 -1;35389 -1;35450 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07184 B08448.31;21826 B08448.92;24524 B08448.120;24748 B08448.68;25107 B08448.41;22727 B08448.82;26563 B08448.42;26621 B08448.69;28226 B08448.43;27523 B08448.89;27660 B08448.44;28495 B08448.70;28737 B08448.45;32181 B08448.83;32302 B08448.46;32671 B08448.71;32815 B08448.47;28081 B08448.93;34691 B08448.56;34736 B08448.76;34768 B08448.57;30499 B08448.86;34891 B08448.58;35158 B08448.77;35189 B08448.59;34947 B08448.91;34989 B08448.60;35214 B08448.78;35245 B08448.61;35287 B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (269203) 67108864, degreeTerms% "07182 1;07183 -1;21850 -1;24535 -1;24751 -1;25112 -1;22731 -1;26565 -1;26622 -1;28233 -1;27530 -1;27673 -1;28510 -1;28752 -1;32188 -1;32309 -1;32679 -1;32823 -1;28081 -1;34691 -1;34736 -1;34768 -1;30499 -1;34891 -1;35158 -1;35189 -1;34947 -1;34989 -1;35214 -1;35245 -1;35287 -1;35338 -1;35389 -1;35450 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07183 B08448.31;21850 B08448.94;24535 B08448.121;24751 B08448.72;25112 B08448.49;22731 B08448.84;26565 B08448.50;26622 B08448.73;28233 B08448.51;27530 B08448.90;27673 B08448.52;28510 B08448.74;28752 B08448.53;32188 B08448.85;32309 B08448.54;32679 B08448.75;32823 B08448.55;28081 B08448.93;34691 B08448.56;34736 B08448.76;34768 B08448.57;30499 B08448.86;34891 B08448.58;35158 B08448.77;35189 B08448.59;34947 B08448.91;34989 B08448.60;35214 B08448.78;35245 B08448.61;35287 B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2726189) 67108864, degreeTerms% "00585 1;00591 -1;01672 -1;01782 -1;03030 -1;03345 -1;03070 -1;03471 -1;03612 -1;03708 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00591 B08448.96;01672 B08448.104;01782 B08448.97;03030 B08448.122;03345 B08448.99;03070 B08448.106;03471 B08448.101;03612 B08448.107;03708 B08448.133"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1297827) 33554432, degreeTerms% "00585 1;00601 -1;01530 -1;01782 -1;02791 -1;03345 -1;02930 -1;03471 -1;03521 -1;03708 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00601 B08448.96;01530 B08448.0;01782 B08448.97;02791 B08448.98;03345 B08448.99;02930 B08448.100;03471 B08448.101;03521 B08448.134;03708 B08448.133"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2536507) 67108864, degreeTerms% "00585 1;00588 -1;02034 -1;03030 -1;02791 -1;03345 -1;03092 -1;03612 -1;03521 -1;03708 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00588 B08448.96;02034 B08448.108;02791 B08448.98;03030 B08448.122;03345 B08448.99;03092 B08448.109;03521 B08448.134;03612 B08448.107;03708 B08448.133"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4802853) 67108864, degreeTerms% "00585 1;00586 -1;02245 -1;03070 -1;02930 -1;03471 -1;03092 -1;03612 -1;03521 -1;03708 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00586 B08448.96;02245 B08448.110;02930 B08448.100;03070 B08448.106;03471 B08448.101;03092 B08448.109;03521 B08448.134;03612 B08448.107;03708 B08448.133"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-306317) 16777216, degreeTerms% "01658 1;01673 -1;04199 -1;04437 -1;07388 -1;08044 -1;05798 -1;06967 -1;10180 -1;10893 -1;05810 -1;06994 -1;10206 -1;10919 -1;08524 -1;09469 -1;11469 -1;11751 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01673 B08448.0;04199 B08448.111;04437 B08448.2;05798 B08448.26;06967 B08448.4;05810 B08448.30;06994 B08448.6;08524 B08448.28;09469 B08448.8;07388 B08448.114;08044 B08448.10;10180 B08448.20;10893 B08448.12;10206 B08448.22;10919 B08448.14;11469 B08448.24;11751 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-371171) 33554432, degreeTerms% "01658 1;01668 -1;04274 -1;04437 -1;07682 -1;08044 -1;06586 -1;06967 -1;10658 -1;10893 -1;06635 -1;06994 -1;10686 -1;10919 -1;09319 -1;09469 -1;11596 -1;11751 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01668 B08448.0;04274 B08448.1;04437 B08448.2;06586 B08448.3;06967 B08448.4;06635 B08448.5;06994 B08448.6;09319 B08448.7;09469 B08448.8;07682 B08448.135;08044 B08448.10;10658 B08448.11;10893 B08448.12;10686 B08448.13;10919 B08448.14;11596 B08448.15;11751 B08448.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (351673) 67108864, degreeTerms% "01658 1;01659 -1;07193 -1;07388 -1;07682 -1;08044 -1;09983 -1;10180 -1;10658 -1;10893 -1;10011 -1;10206 -1;10686 -1;10919 -1;11244 -1;11469 -1;11596 -1;11751 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01659 B08448.0;07193 B08448.17;07388 B08448.114;07682 B08448.135;08044 B08448.10;09983 B08448.19;10180 B08448.20;10658 B08448.11;10893 B08448.12;10011 B08448.21;10206 B08448.22;10686 B08448.13;10919 B08448.14;11244 B08448.23;11469 B08448.24;11596 B08448.15;11751 B08448.16"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-87991) 67108864, degreeTerms% "01658 1;01664 -1;05368 -1;05798 -1;06586 -1;06967 -1;09983 -1;10180 -1;10658 -1;10893 -1;08439 -1;08524 -1;09319 -1;09469 -1;11244 -1;11469 -1;11596 -1;11751 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01664 B08448.0;05368 B08448.25;05798 B08448.26;06586 B08448.3;06967 B08448.4;08439 B08448.27;08524 B08448.28;09319 B08448.7;09469 B08448.8;09983 B08448.19;10180 B08448.20;10658 B08448.11;10893 B08448.12;11244 B08448.23;11469 B08448.24;11596 B08448.15;11751 B08448.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (209053) 67108864, degreeTerms% "01658 1;01661 -1;05403 -1;05810 -1;06635 -1;06994 -1;10011 -1;10206 -1;10686 -1;10919 -1;08439 -1;08524 -1;09319 -1;09469 -1;11244 -1;11469 -1;11596 -1;11751 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01661 B08448.0;05403 B08448.29;05810 B08448.30;06635 B08448.5;06994 B08448.6;08439 B08448.27;08524 B08448.28;09319 B08448.7;09469 B08448.8;10011 B08448.21;10206 B08448.22;10686 B08448.13;10919 B08448.14;11244 B08448.23;11469 B08448.24;11596 B08448.15;11751 B08448.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-983515) 67108864, degreeTerms% "07189 1;07195 -1;16811 -1;17479 -1;19433 -1;20096 -1;19920 -1;20268 -1;23566 -1;23765 -1;24536 -1;25114 -1;26591 -1;28241 -1;27675 -1;28760 -1;32310 -1;32831 -1;24539 -1;25119 -1;26594 -1;28246 -1;27680 -1;28765 -1;32316 -1;32837 -1;34695 -1;34772 -1;34901 -1;35190 -1;34999 -1;35246 -1;35339 -1;35451 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07195 B08448.31;16811 B08448.32;17479 B08448.33;19433 B08448.34;20096 B08448.35;19920 B08448.36;20268 B08448.37;23566 B08448.38;23765 B08448.39;24536 B08448.40;25114 B08448.41;26591 B08448.42;28241 B08448.43;27675 B08448.44;28760 B08448.45;32310 B08448.46;32831 B08448.47;24539 B08448.48;25119 B08448.49;26594 B08448.50;28246 B08448.51;27680 B08448.52;28765 B08448.53;32316 B08448.54;32837 B08448.55;34695 B08448.56;34772 B08448.57;34901 B08448.58;35190 B08448.59;34999 B08448.60;35246 B08448.61;35339 B08448.62;35451 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-255209) 33554432, degreeTerms% "07189 1;07194 -1;17038 -1;17479 -1;19457 -1;20096 -1;20127 -1;20268 -1;23678 -1;23765 -1;24720 -1;25114 -1;26631 -1;28241 -1;28518 -1;28760 -1;32687 -1;32831 -1;24735 -1;25119 -1;26642 -1;28246 -1;28523 -1;28765 -1;32693 -1;32837 -1;34741 -1;34772 -1;35159 -1;35190 -1;35215 -1;35246 -1;35390 -1;35451 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07194 B08448.31;17038 B08448.64;17479 B08448.33;19457 B08448.65;20096 B08448.35;20127 B08448.136;20268 B08448.37;23678 B08448.137;23765 B08448.39;24720 B08448.68;25114 B08448.41;26631 B08448.69;28241 B08448.43;28518 B08448.70;28760 B08448.45;32687 B08448.71;32831 B08448.47;24735 B08448.72;25119 B08448.49;26642 B08448.73;28246 B08448.51;28523 B08448.74;28765 B08448.53;32693 B08448.75;32837 B08448.55;34741 B08448.76;34772 B08448.57;35159 B08448.77;35190 B08448.59;35215 B08448.78;35246 B08448.61;35390 B08448.79;35451 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (911573) 67108864, degreeTerms% "07189 1;07193 -1;17749 -1;19433 -1;19457 -1;20096 -1;23518 -1;23566 -1;23678 -1;23765 -1;22739 -1;26591 -1;26631 -1;28241 -1;32189 -1;32310 -1;32687 -1;32831 -1;22753 -1;26594 -1;26642 -1;28246 -1;32195 -1;32316 -1;32693 -1;32837 -1;30510 -1;34901 -1;35159 -1;35190 -1;35288 -1;35339 -1;35390 -1;35451 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07193 B08448.31;17749 B08448.80;19433 B08448.34;19457 B08448.65;20096 B08448.35;23518 B08448.81;23566 B08448.38;23678 B08448.137;23765 B08448.39;22739 B08448.82;26591 B08448.42;26631 B08448.69;28241 B08448.43;32189 B08448.83;32310 B08448.46;32687 B08448.71;32831 B08448.47;22753 B08448.84;26594 B08448.50;26642 B08448.73;28246 B08448.51;32195 B08448.85;32316 B08448.54;32693 B08448.75;32837 B08448.55;30510 B08448.86;34901 B08448.58;35159 B08448.77;35190 B08448.59;35288 B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (56559) 67108864, degreeTerms% "07189 1;07192 -1;19402 -1;19920 -1;20127 -1;20268 -1;23518 -1;23566 -1;23678 -1;23765 -1;27549 -1;27675 -1;28518 -1;28760 -1;32189 -1;32310 -1;32687 -1;32831 -1;27552 -1;27680 -1;28523 -1;28765 -1;32195 -1;32316 -1;32693 -1;32837 -1;34957 -1;34999 -1;35215 -1;35246 -1;35288 -1;35339 -1;35390 -1;35451 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07192 B08448.31;19402 B08448.88;19920 B08448.36;20127 B08448.136;20268 B08448.37;23518 B08448.81;23566 B08448.38;23678 B08448.137;23765 B08448.39;27549 B08448.89;27675 B08448.44;28518 B08448.70;28760 B08448.45;32189 B08448.83;32310 B08448.46;32687 B08448.71;32831 B08448.47;27552 B08448.90;27680 B08448.52;28523 B08448.74;28765 B08448.53;32195 B08448.85;32316 B08448.54;32693 B08448.75;32837 B08448.55;34957 B08448.91;34999 B08448.60;35215 B08448.78;35246 B08448.61;35288 B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-120271) 33554432, degreeTerms% "07189 1;07191 -1;21830 -1;24536 -1;24720 -1;25114 -1;22739 -1;26591 -1;26631 -1;28241 -1;27549 -1;27675 -1;28518 -1;28760 -1;32189 -1;32310 -1;32687 -1;32831 -1;28083 -1;34695 -1;34741 -1;34772 -1;30510 -1;34901 -1;35159 -1;35190 -1;34957 -1;34999 -1;35215 -1;35246 -1;35288 -1;35339 -1;35390 -1;35451 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07191 B08448.31;21830 B08448.92;24536 B08448.40;24720 B08448.68;25114 B08448.41;22739 B08448.82;26591 B08448.42;26631 B08448.69;28241 B08448.43;27549 B08448.89;27675 B08448.44;28518 B08448.70;28760 B08448.45;32189 B08448.83;32310 B08448.46;32687 B08448.71;32831 B08448.47;28083 B08448.93;34695 B08448.56;34741 B08448.76;34772 B08448.57;30510 B08448.86;34901 B08448.58;35159 B08448.77;35190 B08448.59;34957 B08448.91;34999 B08448.60;35215 B08448.78;35246 B08448.61;35288 B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (45927) 16777216, degreeTerms% "07189 1;07190 -1;21857 -1;24539 -1;24735 -1;25119 -1;22753 -1;26594 -1;26642 -1;28246 -1;27552 -1;27680 -1;28523 -1;28765 -1;32195 -1;32316 -1;32693 -1;32837 -1;28083 -1;34695 -1;34741 -1;34772 -1;30510 -1;34901 -1;35159 -1;35190 -1;34957 -1;34999 -1;35215 -1;35246 -1;35288 -1;35339 -1;35390 -1;35451 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07190 B08448.31;21857 B08448.94;24539 B08448.48;24735 B08448.72;25119 B08448.49;22753 B08448.84;26594 B08448.50;26642 B08448.73;28246 B08448.51;27552 B08448.90;27680 B08448.52;28523 B08448.74;28765 B08448.53;32195 B08448.85;32316 B08448.54;32693 B08448.75;32837 B08448.55;28083 B08448.93;34695 B08448.56;34741 B08448.76;34772 B08448.57;30510 B08448.86;34901 B08448.58;35159 B08448.77;35190 B08448.59;34957 B08448.91;34999 B08448.60;35215 B08448.78;35246 B08448.61;35288 B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4630793) 67108864, degreeTerms% "00616 1;00620 -1;01689 -1;01798 -1;03049 -2;03382 -2;03627 -1;03722 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00620 B08448.96;01689 B08448.104;01798 B08448.97;03049 B08448.122;03382 B08448.99;03049 B08448.106;03382 B08448.101;03627 B08448.123;03722 B08448.133"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-851) 33554432, degreeTerms% "00616 1;00627 -1;01548 -1;01798 -1;02825 -2;03382 -2;03537 -1;03722 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00627 B08448.96;01548 B08448.0;01798 B08448.97;02825 B08448.98;03382 B08448.99;02825 B08448.100;03382 B08448.101;03537 B08448.134;03722 B08448.133"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-823735) 33554432, degreeTerms% "00616 1;00617 -1;02113 -1;03049 -1;02825 -1;03382 -1;03150 -1;03627 -1;03537 -1;03722 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00617 B08448.124;02113 B08448.108;02825 B08448.98;03049 B08448.122;03382 B08448.99;03150 B08448.109;03537 B08448.134;03627 B08448.123;03722 B08448.133"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-823735) 33554432, degreeTerms% "00616 1;00617 -1;02113 -1;03049 -1;02825 -1;03382 -1;03150 -1;03627 -1;03537 -1;03722 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-181765) 16777216, degreeTerms% "01679 1;01690 -1;04205 -1;04443 -1;07393 -1;08050 -1;05803 -2;06980 -2;10187 -2;10900 -2;08529 -1;09476 -1;11476 -1;11757 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01690 B08448.0;04205 B08448.111;04443 B08448.2;05803 B08448.26;06980 B08448.4;05803 B08448.30;06980 B08448.6;08529 B08448.138;09476 B08448.8;07393 B08448.114;08050 B08448.10;10187 B08448.20;10900 B08448.12;10187 B08448.22;10900 B08448.14;11476 B08448.24;11757 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (265755) 67108864, degreeTerms% "01679 1;01686 -1;04281 -1;04443 -1;07688 -1;08050 -1;06600 -2;06980 -2;10665 -2;10900 -2;09326 -1;09476 -1;11602 -1;11757 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01686 B08448.0;04281 B08448.1;04443 B08448.2;06600 B08448.3;06980 B08448.4;06600 B08448.5;06980 B08448.6;09326 B08448.7;09476 B08448.8;07688 B08448.135;08050 B08448.10;10665 B08448.11;10900 B08448.12;10665 B08448.13;10900 B08448.14;11602 B08448.15;11757 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-641427) 8388608, degreeTerms% "01679 1;01680 -1;07199 -1;07393 -1;07688 -1;08050 -1;09990 -2;10187 -2;10665 -2;10900 -2;11251 -1;11476 -1;11602 -1;11757 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01680 B08448.0;07199 B08448.17;07393 B08448.114;07688 B08448.135;08050 B08448.10;09990 B08448.19;10187 B08448.20;10665 B08448.11;10900 B08448.12;09990 B08448.21;10187 B08448.22;10665 B08448.13;10900 B08448.14;11251 B08448.23;11476 B08448.24;11602 B08448.15;11757 B08448.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (627657) 67108864, degreeTerms% "01679 1;01682 -1;05382 -1;05803 -1;06600 -1;06980 -1;09990 -1;10187 -1;10665 -1;10900 -1;08453 -1;08529 -1;09326 -1;09476 -1;11251 -1;11476 -1;11602 -1;11757 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01682 B08448.125;05382 B08448.25;05803 B08448.26;06600 B08448.3;06980 B08448.4;08453 B08448.27;08529 B08448.138;09326 B08448.7;09476 B08448.8;09990 B08448.19;10187 B08448.20;10665 B08448.11;10900 B08448.12;11251 B08448.23;11476 B08448.24;11602 B08448.15;11757 B08448.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (627657) 67108864, degreeTerms% "01679 1;01682 -1;05382 -1;05803 -1;06600 -1;06980 -1;09990 -1;10187 -1;10665 -1;10900 -1;08453 -1;08529 -1;09326 -1;09476 -1;11251 -1;11476 -1;11602 -1;11757 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-170067) 67108864, degreeTerms% "07196 1;07201 -1;16812 -1;17480 -1;19434 -1;20097 -1;19921 -1;20269 -1;23567 -1;23766 -1;24537 -2;25116 -2;26592 -2;28242 -2;27676 -2;28761 -2;32311 -2;32832 -2;34696 -1;34773 -1;34902 -1;35191 -1;35000 -1;35247 -1;35340 -1;35452 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07201 B08448.31;16812 B08448.32;17480 B08448.33;19434 B08448.34;20097 B08448.35;19921 B08448.36;20269 B08448.37;23567 B08448.38;23766 B08448.39;24537 B08448.40;25116 B08448.41;26592 B08448.42;28242 B08448.43;27676 B08448.44;28761 B08448.45;32311 B08448.46;32832 B08448.47;24537 B08448.48;25116 B08448.49;26592 B08448.50;28242 B08448.51;27676 B08448.52;28761 B08448.53;32311 B08448.54;32832 B08448.55;34696 B08448.139;34773 B08448.57;34902 B08448.58;35191 B08448.59;35000 B08448.60;35247 B08448.61;35340 B08448.62;35452 B08448.63"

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
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-119613) 67108864, degreeTerms% "07196 1;07200 -1;17039 -1;17480 -1;19458 -1;20097 -1;20128 -1;20269 -1;23679 -1;23766 -1;24722 -2;25116 -2;26633 -2;28242 -2;28519 -2;28761 -2;32688 -2;32832 -2;34742 -1;34773 -1;35160 -1;35191 -1;35216 -1;35247 -1;35391 -1;35452 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07200 B08448.31;17039 B08448.64;17480 B08448.33;19458 B08448.65;20097 B08448.35;20128 B08448.136;20269 B08448.37;23679 B08448.137;23766 B08448.39;24722 B08448.68;25116 B08448.41;26633 B08448.69;28242 B08448.43;28519 B08448.70;28761 B08448.45;32688 B08448.71;32832 B08448.47;24722 B08448.72;25116 B08448.49;26633 B08448.73;28242 B08448.51;28519 B08448.74;28761 B08448.53;32688 B08448.75;32832 B08448.55;34742 B08448.76;34773 B08448.57;35160 B08448.77;35191 B08448.59;35216 B08448.78;35247 B08448.61;35391 B08448.79;35452 B08448.63"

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
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1675083) 67108864, degreeTerms% "07196 1;07199 -1;17750 -1;19434 -1;19458 -1;20097 -1;23519 -1;23567 -1;23679 -1;23766 -1;22743 -2;26592 -2;26633 -2;28242 -2;32190 -2;32311 -2;32688 -2;32832 -2;30512 -1;34902 -1;35160 -1;35191 -1;35289 -1;35340 -1;35391 -1;35452 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07199 B08448.31;17750 B08448.80;19434 B08448.34;19458 B08448.65;20097 B08448.35;23519 B08448.81;23567 B08448.38;23679 B08448.137;23766 B08448.39;22743 B08448.82;26592 B08448.42;26633 B08448.69;28242 B08448.43;32190 B08448.83;32311 B08448.46;32688 B08448.71;32832 B08448.47;22743 B08448.84;26592 B08448.50;26633 B08448.73;28242 B08448.51;32190 B08448.85;32311 B08448.54;32688 B08448.75;32832 B08448.55;30512 B08448.86;34902 B08448.58;35160 B08448.77;35191 B08448.59;35289 B08448.87;35340 B08448.62;35391 B08448.79;35452 B08448.63"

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
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1559869) 67108864, degreeTerms% "07196 1;07198 -1;19403 -1;19921 -1;20128 -1;20269 -1;23519 -1;23567 -1;23679 -1;23766 -1;27550 -2;27676 -2;28519 -2;28761 -2;32190 -2;32311 -2;32688 -2;32832 -2;34958 -1;35000 -1;35216 -1;35247 -1;35289 -1;35340 -1;35391 -1;35452 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07198 B08448.31;19403 B08448.88;19921 B08448.36;20128 B08448.136;20269 B08448.37;23519 B08448.81;23567 B08448.38;23679 B08448.137;23766 B08448.39;27550 B08448.89;27676 B08448.44;28519 B08448.70;28761 B08448.45;32190 B08448.83;32311 B08448.46;32688 B08448.71;32832 B08448.47;27550 B08448.90;27676 B08448.52;28519 B08448.74;28761 B08448.53;32190 B08448.85;32311 B08448.54;32688 B08448.75;32832 B08448.55;34958 B08448.91;35000 B08448.60;35216 B08448.78;35247 B08448.61;35289 B08448.87;35340 B08448.62;35391 B08448.79;35452 B08448.63"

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
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-157463) 67108864, degreeTerms% "07196 1;07197 -1;21836 -1;24537 -1;24722 -1;25116 -1;22743 -1;26592 -1;26633 -1;28242 -1;27550 -1;27676 -1;28519 -1;28761 -1;32190 -1;32311 -1;32688 -1;32832 -1;28085 -1;34696 -1;34742 -1;34773 -1;30512 -1;34902 -1;35160 -1;35191 -1;34958 -1;35000 -1;35216 -1;35247 -1;35289 -1;35340 -1;35391 -1;35452 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07197 B08448.95;21836 B08448.92;24537 B08448.40;24722 B08448.68;25116 B08448.41;22743 B08448.82;26592 B08448.42;26633 B08448.69;28242 B08448.43;27550 B08448.89;27676 B08448.44;28519 B08448.70;28761 B08448.45;32190 B08448.83;32311 B08448.46;32688 B08448.71;32832 B08448.47;28085 B08448.93;34696 B08448.139;34742 B08448.76;34773 B08448.57;30512 B08448.86;34902 B08448.58;35160 B08448.77;35191 B08448.59;34958 B08448.91;35000 B08448.60;35216 B08448.78;35247 B08448.61;35289 B08448.87;35340 B08448.62;35391 B08448.79;35452 B08448.63"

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-157463) 67108864, degreeTerms% "07196 1;07197 -1;21836 -1;24537 -1;24722 -1;25116 -1;22743 -1;26592 -1;26633 -1;28242 -1;27550 -1;27676 -1;28519 -1;28761 -1;32190 -1;32311 -1;32688 -1;32832 -1;28085 -1;34696 -1;34742 -1;34773 -1;30512 -1;34902 -1;35160 -1;35191 -1;34958 -1;35000 -1;35216 -1;35247 -1;35289 -1;35340 -1;35391 -1;35452 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-6925) 2097152, degreeTerms% "07202 1;07208 -1;16813 -1;17481 -1;19421 -1;20099 -1;19922 -1;20271 -1;23569 -1;23769 -1;24538 -1;25117 -1;26566 -1;28244 -1;27678 -1;28763 -1;32315 -1;32836 -1;24541 -1;25120 -1;26567 -1;28248 -1;27682 -1;28767 -1;32320 -1;32841 -1;34698 -1;34776 -1;34903 -1;35192 -1;35001 -1;35248 -1;35341 -1;35453 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07208 B08448.31;16813 B08448.32;17481 B08448.33;19421 B08448.34;20099 B08448.35;19922 B08448.36;20271 B08448.37;23569 B08448.38;23769 B08448.39;24538 B08448.40;25117 B08448.41;26566 B08448.42;28244 B08448.43;27678 B08448.44;28763 B08448.45;32315 B08448.46;32836 B08448.47;24541 B08448.48;25120 B08448.49;26567 B08448.50;28248 B08448.51;27682 B08448.52;28767 B08448.53;32320 B08448.54;32841 B08448.55;34698 B08448.56;34776 B08448.57;34903 B08448.58;35192 B08448.59;35001 B08448.60;35248 B08448.61;35341 B08448.62;35453 B08448.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-271069) 8388608, degreeTerms% "07202 1;07207 -1;17044 -1;17481 -1;19450 -1;20099 -1;20131 -1;20271 -1;23683 -1;23769 -1;24726 -1;25117 -1;26618 -1;28244 -1;28521 -1;28763 -1;32692 -1;32836 -1;24739 -1;25120 -1;26620 -1;28248 -1;28525 -1;28767 -1;32697 -1;32841 -1;34745 -1;34776 -1;35161 -1;35192 -1;35217 -1;35248 -1;35392 -1;35453 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07207 B08448.31;17044 B08448.64;17481 B08448.33;19450 B08448.65;20099 B08448.35;20131 B08448.136;20271 B08448.37;23683 B08448.137;23769 B08448.39;24726 B08448.68;25117 B08448.41;26618 B08448.69;28244 B08448.43;28521 B08448.70;28763 B08448.45;32692 B08448.71;32836 B08448.47;24739 B08448.72;25120 B08448.49;26620 B08448.73;28248 B08448.51;28525 B08448.74;28767 B08448.53;32697 B08448.75;32841 B08448.55;34745 B08448.76;34776 B08448.57;35161 B08448.77;35192 B08448.59;35217 B08448.78;35248 B08448.61;35392 B08448.79;35453 B08448.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (42143) 4194304, degreeTerms% "07202 1;07206 -1;17741 -1;19421 -1;19450 -1;20099 -1;23520 -1;23569 -1;23683 -1;23769 -1;22728 -1;26566 -1;26618 -1;28244 -1;32194 -1;32315 -1;32692 -1;32836 -1;22732 -1;26567 -1;26620 -1;28248 -1;32199 -1;32320 -1;32697 -1;32841 -1;30500 -1;34903 -1;35161 -1;35192 -1;35290 -1;35341 -1;35392 -1;35453 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07206 B08448.31;17741 B08448.80;19421 B08448.34;19450 B08448.65;20099 B08448.35;23520 B08448.81;23569 B08448.38;23683 B08448.137;23769 B08448.39;22728 B08448.82;26566 B08448.42;26618 B08448.69;28244 B08448.43;32194 B08448.83;32315 B08448.46;32692 B08448.71;32836 B08448.47;22732 B08448.84;26567 B08448.50;26620 B08448.73;28248 B08448.51;32199 B08448.85;32320 B08448.54;32697 B08448.75;32841 B08448.55;30500 B08448.86;34903 B08448.58;35161 B08448.77;35192 B08448.59;35290 B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1105627) 67108864, degreeTerms% "07202 1;07205 -1;19385 -1;19922 -1;20131 -1;20271 -1;23520 -1;23569 -1;23683 -1;23769 -1;27546 -1;27678 -1;28521 -1;28763 -1;32194 -1;32315 -1;32692 -1;32836 -1;27547 -1;27682 -1;28525 -1;28767 -1;32199 -1;32320 -1;32697 -1;32841 -1;34959 -1;35001 -1;35217 -1;35248 -1;35290 -1;35341 -1;35392 -1;35453 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07205 B08448.31;19385 B08448.88;19922 B08448.36;20131 B08448.136;20271 B08448.37;23520 B08448.81;23569 B08448.38;23683 B08448.137;23769 B08448.39;27546 B08448.89;27678 B08448.44;28521 B08448.70;28763 B08448.45;32194 B08448.83;32315 B08448.46;32692 B08448.71;32836 B08448.47;27547 B08448.90;27682 B08448.52;28525 B08448.74;28767 B08448.53;32199 B08448.85;32320 B08448.54;32697 B08448.75;32841 B08448.55;34959 B08448.91;35001 B08448.60;35217 B08448.78;35248 B08448.61;35290 B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-633507) 33554432, degreeTerms% "07202 1;07204 -1;21833 -1;24538 -1;24726 -1;25117 -1;22728 -1;26566 -1;26618 -1;28244 -1;27546 -1;27678 -1;28521 -1;28763 -1;32194 -1;32315 -1;32692 -1;32836 -1;28088 -1;34698 -1;34745 -1;34776 -1;30500 -1;34903 -1;35161 -1;35192 -1;34959 -1;35001 -1;35217 -1;35248 -1;35290 -1;35341 -1;35392 -1;35453 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07204 B08448.31;21833 B08448.92;24538 B08448.40;24726 B08448.68;25117 B08448.41;22728 B08448.82;26566 B08448.42;26618 B08448.69;28244 B08448.43;27546 B08448.89;27678 B08448.44;28521 B08448.70;28763 B08448.45;32194 B08448.83;32315 B08448.46;32692 B08448.71;32836 B08448.47;28088 B08448.93;34698 B08448.56;34745 B08448.76;34776 B08448.57;30500 B08448.86;34903 B08448.58;35161 B08448.77;35192 B08448.59;34959 B08448.91;35001 B08448.60;35217 B08448.78;35248 B08448.61;35290 B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-548959) 67108864, degreeTerms% "07202 1;07203 -1;21851 -1;24541 -1;24739 -1;25120 -1;22732 -1;26567 -1;26620 -1;28248 -1;27547 -1;27682 -1;28525 -1;28767 -1;32199 -1;32320 -1;32697 -1;32841 -1;28088 -1;34698 -1;34745 -1;34776 -1;30500 -1;34903 -1;35161 -1;35192 -1;34959 -1;35001 -1;35217 -1;35248 -1;35290 -1;35341 -1;35392 -1;35453 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07203 B08448.31;21851 B08448.94;24541 B08448.48;24739 B08448.72;25120 B08448.49;22732 B08448.84;26567 B08448.50;26620 B08448.73;28248 B08448.51;27547 B08448.90;27682 B08448.52;28525 B08448.74;28767 B08448.53;32199 B08448.85;32320 B08448.54;32697 B08448.75;32841 B08448.55;28088 B08448.93;34698 B08448.56;34745 B08448.76;34776 B08448.57;30500 B08448.86;34903 B08448.58;35161 B08448.77;35192 B08448.59;34959 B08448.91;35001 B08448.60;35217 B08448.78;35248 B08448.61;35290 B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2665273) 67108864, degreeTerms% "07209 1;07214 -1;16814 -1;17482 -1;19417 -1;20102 -1;19923 -1;20274 -1;23572 -1;23775 -1;24542 -2;25122 -2;26561 -2;28253 -2;27687 -2;28772 -2;32330 -2;32851 -2;34699 -1;34777 -1;34904 -1;35193 -1;35002 -1;35249 -1;35342 -1;35454 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07214 B08448.31;16814 B08448.32;17482 B08448.33;19417 B08448.34;20102 B08448.35;19923 B08448.36;20274 B08448.37;23572 B08448.38;23775 B08448.39;24542 B08448.40;25122 B08448.41;26561 B08448.42;28253 B08448.43;27687 B08448.44;28772 B08448.45;32330 B08448.46;32851 B08448.47;24542 B08448.48;25122 B08448.49;26561 B08448.50;28253 B08448.51;27687 B08448.52;28772 B08448.53;32330 B08448.54;32851 B08448.55;34699 B08448.56;34777 B08448.57;34904 B08448.58;35193 B08448.59;35002 B08448.60;35249 B08448.61;35342 B08448.62;35454 B08448.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1168663) 67108864, degreeTerms% "07209 1;07213 -1;17055 -1;17482 -1;19448 -1;20102 -1;20133 -1;20274 -1;23687 -1;23775 -1;24753 -2;25122 -2;26616 -2;28253 -2;28530 -2;28772 -2;32707 -2;32851 -2;34749 -1;34777 -1;35162 -1;35193 -1;35218 -1;35249 -1;35393 -1;35454 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07213 B08448.31;17055 B08448.64;17482 B08448.33;19448 B08448.65;20102 B08448.35;20133 B08448.136;20274 B08448.37;23687 B08448.137;23775 B08448.39;24753 B08448.68;25122 B08448.41;26616 B08448.69;28253 B08448.43;28530 B08448.70;28772 B08448.45;32707 B08448.71;32851 B08448.47;24753 B08448.72;25122 B08448.49;26616 B08448.73;28253 B08448.51;28530 B08448.74;28772 B08448.53;32707 B08448.75;32851 B08448.55;34749 B08448.76;34777 B08448.57;35162 B08448.77;35193 B08448.59;35218 B08448.78;35249 B08448.61;35393 B08448.79;35454 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (366105) 33554432, degreeTerms% "07209 1;07212 -1;17737 -1;19417 -1;19448 -1;20102 -1;23522 -1;23572 -1;23687 -1;23775 -1;22726 -2;26561 -2;26616 -2;28253 -2;32209 -2;32330 -2;32707 -2;32851 -2;30498 -1;34904 -1;35162 -1;35193 -1;35291 -1;35342 -1;35393 -1;35454 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07212 B08448.31;17737 B08448.80;19417 B08448.34;19448 B08448.65;20102 B08448.35;23522 B08448.81;23572 B08448.38;23687 B08448.137;23775 B08448.39;22726 B08448.82;26561 B08448.42;26616 B08448.69;28253 B08448.43;32209 B08448.83;32330 B08448.46;32707 B08448.71;32851 B08448.47;22726 B08448.84;26561 B08448.50;26616 B08448.73;28253 B08448.51;32209 B08448.85;32330 B08448.54;32707 B08448.75;32851 B08448.55;30498 B08448.86;34904 B08448.58;35162 B08448.77;35193 B08448.59;35291 B08448.87;35342 B08448.62;35393 B08448.79;35454 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (401503) 16777216, degreeTerms% "07209 1;07211 -1;19380 -1;19923 -1;20133 -1;20274 -1;23522 -1;23572 -1;23687 -1;23775 -1;27545 -2;27687 -2;28530 -2;28772 -2;32209 -2;32330 -2;32707 -2;32851 -2;34960 -1;35002 -1;35218 -1;35249 -1;35291 -1;35342 -1;35393 -1;35454 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07211 B08448.31;19380 B08448.88;19923 B08448.36;20133 B08448.136;20274 B08448.37;23522 B08448.81;23572 B08448.38;23687 B08448.137;23775 B08448.39;27545 B08448.89;27687 B08448.44;28530 B08448.70;28772 B08448.45;32209 B08448.83;32330 B08448.46;32707 B08448.71;32851 B08448.47;27545 B08448.90;27687 B08448.52;28530 B08448.74;28772 B08448.53;32209 B08448.85;32330 B08448.54;32707 B08448.75;32851 B08448.55;34960 B08448.91;35002 B08448.60;35218 B08448.78;35249 B08448.61;35291 B08448.87;35342 B08448.62;35393 B08448.79;35454 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-599933) 67108864, degreeTerms% "07209 1;07210 -1;21848 -1;24542 -1;24753 -1;25122 -1;22726 -1;26561 -1;26616 -1;28253 -1;27545 -1;27687 -1;28530 -1;28772 -1;32209 -1;32330 -1;32707 -1;32851 -1;28098 -1;34699 -1;34749 -1;34777 -1;30498 -1;34904 -1;35162 -1;35193 -1;34960 -1;35002 -1;35218 -1;35249 -1;35291 -1;35342 -1;35393 -1;35454 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07210 B08448.95;21848 B08448.92;24542 B08448.40;24753 B08448.68;25122 B08448.41;22726 B08448.82;26561 B08448.42;26616 B08448.69;28253 B08448.43;27545 B08448.89;27687 B08448.44;28530 B08448.70;28772 B08448.45;32209 B08448.83;32330 B08448.46;32707 B08448.71;32851 B08448.47;28098 B08448.93;34699 B08448.56;34749 B08448.76;34777 B08448.57;30498 B08448.86;34904 B08448.58;35162 B08448.77;35193 B08448.59;34960 B08448.91;35002 B08448.60;35218 B08448.78;35249 B08448.61;35291 B08448.87;35342 B08448.62;35393 B08448.79;35454 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-599933) 67108864, degreeTerms% "07209 1;07210 -1;21848 -1;24542 -1;24753 -1;25122 -1;22726 -1;26561 -1;26616 -1;28253 -1;27545 -1;27687 -1;28530 -1;28772 -1;32209 -1;32330 -1;32707 -1;32851 -1;28098 -1;34699 -1;34749 -1;34777 -1;30498 -1;34904 -1;35162 -1;35193 -1;34960 -1;35002 -1;35218 -1;35249 -1;35291 -1;35342 -1;35393 -1;35454 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3059849) 67108864, degreeTerms% "07215 1;07220 -1;16815 -1;17483 -1;19904 -1;20275 -1;19915 -1;20290 -1;23574 -1;23844 -1;24570 -2;25238 -2;27635 -2;28775 -2;27669 -2;28805 -2;32427 -2;32968 -2;32545 -1;34806 -1;35011 -1;35301 -1;35018 -1;35309 -1;35479 -1;35566 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07220 B08448.140;16815 B08448.141;17483 B08448.142;19904 B08448.143;20275 B08448.144;19915 B08448.145;20290 B08448.146;23574 B08448.147;23844 B08448.148;24570 B08448.149;25238 B08448.150;27635 B08448.151;28775 B08448.152;27669 B08448.153;28805 B08448.154;32427 B08448.155;32968 B08448.156;24570 B08448.157;25238 B08448.158;27635 B08448.159;28775 B08448.160;27669 B08448.161;28805 B08448.162;32427 B08448.163;32968 B08448.164;32545 B08448.165;34806 B08448.166;35011 B08448.167;35301 B08448.168;35018 B08448.169;35309 B08448.170;35479 B08448.171;35566 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (121691) 67108864, degreeTerms% "07215 1;07219 -1;17288 -1;17483 -1;20135 -1;20275 -1;20142 -1;20290 -1;23776 -1;23844 -1;25155 -2;25238 -2;28533 -2;28775 -2;28552 -2;28805 -2;32852 -2;32968 -2;34778 -1;34806 -1;35250 -1;35301 -1;35258 -1;35309 -1;35521 -1;35566 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07219 B08448.140;17288 B08448.173;17483 B08448.142;20135 B08448.174;20275 B08448.144;20142 B08448.175;20290 B08448.146;23776 B08448.176;23844 B08448.148;25155 B08448.177;25238 B08448.150;28533 B08448.178;28775 B08448.152;28552 B08448.179;28805 B08448.154;32852 B08448.180;32968 B08448.156;25155 B08448.181;25238 B08448.158;28533 B08448.182;28775 B08448.160;28552 B08448.183;28805 B08448.162;32852 B08448.184;32968 B08448.164;34778 B08448.185;34806 B08448.166;35250 B08448.186;35301 B08448.168;35258 B08448.187;35309 B08448.170;35521 B08448.188;35566 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-99145) 16777216, degreeTerms% "07215 1;07218 -1;18938 -1;19904 -1;20135 -1;20275 -1;23526 -1;23574 -1;23776 -1;23844 -1;27465 -2;27635 -2;28533 -2;28775 -2;32331 -2;32427 -2;32852 -2;32968 -2;33109 -1;35011 -1;35250 -1;35301 -1;35455 -1;35479 -1;35521 -1;35566 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07218 B08448.140;18938 B08448.189;19904 B08448.143;20135 B08448.174;20275 B08448.144;23526 B08448.190;23574 B08448.147;23776 B08448.176;23844 B08448.148;27465 B08448.191;27635 B08448.151;28533 B08448.178;28775 B08448.152;32331 B08448.192;32427 B08448.155;32852 B08448.180;32968 B08448.156;27465 B08448.193;27635 B08448.159;28533 B08448.182;28775 B08448.160;32331 B08448.194;32427 B08448.163;32852 B08448.184;32968 B08448.164;33109 B08448.195;35011 B08448.167;35250 B08448.186;35301 B08448.168;35455 B08448.196;35479 B08448.171;35521 B08448.188;35566 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-217439) 67108864, degreeTerms% "07215 1;07217 -1;18958 -1;19915 -1;20142 -1;20290 -1;23526 -1;23574 -1;23776 -1;23844 -1;27489 -2;27669 -2;28552 -2;28805 -2;32331 -2;32427 -2;32852 -2;32968 -2;33118 -1;35018 -1;35258 -1;35309 -1;35455 -1;35479 -1;35521 -1;35566 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07217 B08448.140;18958 B08448.197;19915 B08448.145;20142 B08448.175;20290 B08448.146;23526 B08448.190;23574 B08448.147;23776 B08448.176;23844 B08448.148;27489 B08448.198;27669 B08448.153;28552 B08448.179;28805 B08448.154;32331 B08448.192;32427 B08448.155;32852 B08448.180;32968 B08448.156;27489 B08448.199;27669 B08448.161;28552 B08448.183;28805 B08448.162;32331 B08448.194;32427 B08448.163;32852 B08448.184;32968 B08448.164;33118 B08448.200;35018 B08448.169;35258 B08448.187;35309 B08448.170;35455 B08448.196;35479 B08448.171;35521 B08448.188;35566 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08560
end
