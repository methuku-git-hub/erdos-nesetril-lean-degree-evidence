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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07872
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31883) 33554432, degreeTerms% "06786 1;06791 -1;17244 -1;17413 -1;19643 -1;19834 -1;19648 -1;19838 -1;23356 -1;23442 -1;24357 -1;24427 -1;27095 -1;27228 -1;27110 -1;27234 -1;31180 -1;31242 -1;25437 -1;25521 -1;29397 -1;29553 -1;29402 -1;29558 -1;31924 -1;31986 -1;32896 -1;32954 -1;34097 -1;34188 -1;34100 -1;34191 -1;34517 -1;34589 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06791 B07872.0;17244 B07872.1;17413 B07872.2;19643 B07872.3;19834 B07872.4;19648 B07872.5;19838 B07872.6;23356 B07872.7;23442 B07872.8;24357 B07872.9;24427 B07872.10;27095 B07872.11;27228 B07872.12;27110 B07872.13;27234 B07872.14;31180 B07872.15;31242 B07872.16;25437 B07872.17;25521 B07872.18;29397 B07872.19;29553 B07872.20;29402 B07872.21;29558 B07872.22;31924 B07872.23;31986 B07872.24;32896 B07872.25;32954 B07872.26;34097 B07872.27;34188 B07872.28;34100 B07872.29;34191 B07872.30;34517 B07872.31;34589 B07872.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (54761) 8388608, degreeTerms% "06786 1;06790 -1;18498 -1;18777 -1;19643 -1;19834 -1;22833 -1;23108 -1;23356 -1;23442 -1;26142 -1;26363 -1;27095 -1;27228 -1;30654 -1;30706 -1;31180 -1;31242 -1;28693 -1;28825 -1;29397 -1;29553 -1;31536 -1;31588 -1;31924 -1;31986 -1;33577 -1;33655 -1;34097 -1;34188 -1;34418 -1;34456 -1;34517 -1;34589 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06790 B07872.0;18498 B07872.33;18777 B07872.34;19643 B07872.3;19834 B07872.4;22833 B07872.35;23108 B07872.36;23356 B07872.7;23442 B07872.8;26142 B07872.37;26363 B07872.38;27095 B07872.11;27228 B07872.12;30654 B07872.39;30706 B07872.40;31180 B07872.15;31242 B07872.16;28693 B07872.41;28825 B07872.42;29397 B07872.19;29553 B07872.20;31536 B07872.43;31588 B07872.44;31924 B07872.23;31986 B07872.24;33577 B07872.45;33655 B07872.46;34097 B07872.27;34188 B07872.28;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1486053) 67108864, degreeTerms% "06786 1;06789 -1;18504 -1;18783 -1;19648 -1;19838 -1;22833 -1;23108 -1;23356 -1;23442 -1;26153 -1;26374 -1;27110 -1;27234 -1;30654 -1;30706 -1;31180 -1;31242 -1;28698 -1;28830 -1;29402 -1;29558 -1;31536 -1;31588 -1;31924 -1;31986 -1;33580 -1;33658 -1;34100 -1;34191 -1;34418 -1;34456 -1;34517 -1;34589 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06789 B07872.0;18504 B07872.49;18783 B07872.50;19648 B07872.5;19838 B07872.6;22833 B07872.35;23108 B07872.36;23356 B07872.7;23442 B07872.8;26153 B07872.51;26374 B07872.52;27110 B07872.13;27234 B07872.14;30654 B07872.39;30706 B07872.40;31180 B07872.15;31242 B07872.16;28698 B07872.53;28830 B07872.54;29402 B07872.21;29558 B07872.22;31536 B07872.43;31588 B07872.44;31924 B07872.23;31986 B07872.24;33580 B07872.55;33658 B07872.56;34100 B07872.29;34191 B07872.30;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-667747) 33554432, degreeTerms% "06786 1;06788 -1;21956 -1;22394 -1;24357 -1;24427 -1;26142 -1;26363 -1;27095 -1;27228 -1;26153 -1;26374 -1;27110 -1;27234 -1;30654 -1;30706 -1;31180 -1;31242 -1;32366 -1;32414 -1;32896 -1;32954 -1;33577 -1;33655 -1;34097 -1;34188 -1;33580 -1;33658 -1;34100 -1;34191 -1;34418 -1;34456 -1;34517 -1;34589 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06788 B07872.0;21956 B07872.57;22394 B07872.58;24357 B07872.9;24427 B07872.10;26142 B07872.37;26363 B07872.38;27095 B07872.11;27228 B07872.12;26153 B07872.51;26374 B07872.52;27110 B07872.13;27234 B07872.14;30654 B07872.39;30706 B07872.40;31180 B07872.15;31242 B07872.16;32366 B07872.59;32414 B07872.60;32896 B07872.25;32954 B07872.26;33577 B07872.45;33655 B07872.46;34097 B07872.27;34188 B07872.28;33580 B07872.55;33658 B07872.56;34100 B07872.29;34191 B07872.30;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (593449) 67108864, degreeTerms% "06786 1;06787 -1;25079 -1;25263 -1;25437 -1;25521 -1;28693 -1;28825 -1;29397 -1;29553 -1;28698 -1;28830 -1;29402 -1;29558 -1;31536 -1;31588 -1;31924 -1;31986 -1;32366 -1;32414 -1;32896 -1;32954 -1;33577 -1;33655 -1;34097 -1;34188 -1;33580 -1;33658 -1;34100 -1;34191 -1;34418 -1;34456 -1;34517 -1;34589 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06787 B07872.0;25079 B07872.61;25263 B07872.62;25437 B07872.17;25521 B07872.18;28693 B07872.41;28825 B07872.42;29397 B07872.19;29553 B07872.20;28698 B07872.53;28830 B07872.54;29402 B07872.21;29558 B07872.22;31536 B07872.43;31588 B07872.44;31924 B07872.23;31986 B07872.24;32366 B07872.59;32414 B07872.60;32896 B07872.25;32954 B07872.26;33577 B07872.45;33655 B07872.46;34097 B07872.27;34188 B07872.28;33580 B07872.55;33658 B07872.56;34100 B07872.29;34191 B07872.30;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3204833) 67108864, degreeTerms% "03225 1;03228 -1;06798 -1;08111 -1;10725 -2;11581 -2;14011 -1;14377 -1;12965 -1;14495 -1;14861 -2;15202 -2;15508 -1;15680 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03228 B07872.63;06798 B07872.64;08111 B07872.65;10725 B07872.66;11581 B07872.67;10725 B07872.68;11581 B07872.69;14011 B07872.70;14377 B07872.71;12965 B07872.72;14495 B07872.73;14861 B07872.74;15202 B07872.75;14861 B07872.76;15202 B07872.77;15508 B07872.78;15680 B07872.79"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2140735) 67108864, degreeTerms% "03225 1;03232 -1;06714 -1;08111 -1;10534 -2;11581 -2;13937 -1;14377 -1;12833 -1;14495 -1;14724 -2;15202 -2;15488 -1;15680 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03232 B07872.63;06714 B07872.0;08111 B07872.65;10534 B07872.80;11581 B07872.67;10534 B07872.81;11581 B07872.69;13937 B07872.82;14377 B07872.71;12833 B07872.83;14495 B07872.73;14724 B07872.84;15202 B07872.75;14724 B07872.85;15202 B07872.77;15488 B07872.86;15680 B07872.79"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-111133) 8388608, degreeTerms% "03225 1;03227 -1;08469 -1;10725 -1;10534 -1;11581 -1;11067 -1;14011 -1;13937 -1;14377 -1;11198 -1;14861 -1;14724 -1;15202 -1;11823 -1;15508 -1;15488 -1;15680 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03227 B07872.87;08469 B07872.88;10534 B07872.80;10725 B07872.66;11581 B07872.67;11067 B07872.89;13937 B07872.82;14011 B07872.70;14377 B07872.71;11198 B07872.90;14724 B07872.84;14861 B07872.74;15202 B07872.75;11823 B07872.91;15488 B07872.86;15508 B07872.78;15680 B07872.79"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-111133) 8388608, degreeTerms% "03225 1;03227 -1;08469 -1;10725 -1;10534 -1;11581 -1;11067 -1;14011 -1;13937 -1;14377 -1;11198 -1;14861 -1;14724 -1;15202 -1;11823 -1;15508 -1;15488 -1;15680 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3802631) 67108864, degreeTerms% "03225 1;03226 -1;09090 -1;12965 -1;12833 -1;14495 -1;11198 -2;14861 -2;14724 -2;15202 -2;11823 -1;15508 -1;15488 -1;15680 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03226 B07872.63;09090 B07872.92;12833 B07872.83;12965 B07872.72;14495 B07872.73;11198 B07872.90;14724 B07872.84;14861 B07872.74;15202 B07872.75;11198 B07872.93;14724 B07872.85;14861 B07872.76;15202 B07872.77;11823 B07872.91;15488 B07872.86;15508 B07872.78;15680 B07872.79"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-967129) 16777216, degreeTerms% "06793 1;06798 -1;16638 -1;17414 -1;18790 -2;19840 -2;23111 -1;23444 -1;22385 -1;24424 -1;26376 -2;27230 -2;30707 -1;31243 -1;25264 -1;25522 -1;28831 -2;29559 -2;31589 -1;31987 -1;32415 -1;32955 -1;33659 -2;34192 -2;34457 -1;34590 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06798 B07872.0;16638 B07872.94;17414 B07872.2;18790 B07872.34;19840 B07872.4;18790 B07872.50;19840 B07872.6;23111 B07872.36;23444 B07872.8;22385 B07872.58;24424 B07872.95;26376 B07872.38;27230 B07872.12;26376 B07872.52;27230 B07872.96;30707 B07872.40;31243 B07872.16;25264 B07872.62;25522 B07872.18;28831 B07872.42;29559 B07872.20;28831 B07872.54;29559 B07872.22;31589 B07872.44;31987 B07872.24;32415 B07872.60;32955 B07872.26;33659 B07872.46;34192 B07872.28;33659 B07872.56;34192 B07872.30;34457 B07872.48;34590 B07872.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1274177) 16777216, degreeTerms% "06793 1;06797 -1;17245 -1;17414 -1;19654 -2;19840 -2;23363 -1;23444 -1;24348 -1;24424 -1;27103 -2;27230 -2;31181 -1;31243 -1;25444 -1;25522 -1;29403 -2;29559 -2;31925 -1;31987 -1;32897 -1;32955 -1;34101 -2;34192 -2;34518 -1;34590 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06797 B07872.0;17245 B07872.1;17414 B07872.2;19654 B07872.3;19840 B07872.4;19654 B07872.5;19840 B07872.6;23363 B07872.7;23444 B07872.8;24348 B07872.9;24424 B07872.95;27103 B07872.11;27230 B07872.12;27103 B07872.13;27230 B07872.96;31181 B07872.15;31243 B07872.16;25444 B07872.17;25522 B07872.18;29403 B07872.19;29559 B07872.20;29403 B07872.21;29559 B07872.22;31925 B07872.23;31987 B07872.24;32897 B07872.25;32955 B07872.26;34101 B07872.27;34192 B07872.28;34101 B07872.29;34192 B07872.30;34518 B07872.31;34590 B07872.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2263) 262144, degreeTerms% "06793 1;06796 -1;18511 -1;18790 -1;19654 -1;19840 -1;22836 -1;23111 -1;23363 -1;23444 -1;26155 -1;26376 -1;27103 -1;27230 -1;30655 -1;30707 -1;31181 -1;31243 -1;28699 -1;28831 -1;29403 -1;29559 -1;31537 -1;31589 -1;31925 -1;31987 -1;33581 -1;33659 -1;34101 -1;34192 -1;34419 -1;34457 -1;34518 -1;34590 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06796 B07872.97;18511 B07872.33;18790 B07872.34;19654 B07872.3;19840 B07872.4;22836 B07872.35;23111 B07872.36;23363 B07872.7;23444 B07872.8;26155 B07872.37;26376 B07872.38;27103 B07872.11;27230 B07872.12;30655 B07872.39;30707 B07872.40;31181 B07872.15;31243 B07872.16;28699 B07872.41;28831 B07872.42;29403 B07872.19;29559 B07872.20;31537 B07872.43;31589 B07872.44;31925 B07872.23;31987 B07872.24;33581 B07872.45;33659 B07872.46;34101 B07872.27;34192 B07872.28;34419 B07872.47;34457 B07872.48;34518 B07872.31;34590 B07872.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2263) 262144, degreeTerms% "06793 1;06796 -1;18511 -1;18790 -1;19654 -1;19840 -1;22836 -1;23111 -1;23363 -1;23444 -1;26155 -1;26376 -1;27103 -1;27230 -1;30655 -1;30707 -1;31181 -1;31243 -1;28699 -1;28831 -1;29403 -1;29559 -1;31537 -1;31589 -1;31925 -1;31987 -1;33581 -1;33659 -1;34101 -1;34192 -1;34419 -1;34457 -1;34518 -1;34590 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1601377) 33554432, degreeTerms% "06793 1;06795 -1;21947 -1;22385 -1;24348 -1;24424 -1;26155 -2;26376 -2;27103 -2;27230 -2;30655 -1;30707 -1;31181 -1;31243 -1;32367 -1;32415 -1;32897 -1;32955 -1;33581 -2;33659 -2;34101 -2;34192 -2;34419 -1;34457 -1;34518 -1;34590 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06795 B07872.0;21947 B07872.57;22385 B07872.58;24348 B07872.9;24424 B07872.95;26155 B07872.37;26376 B07872.38;27103 B07872.11;27230 B07872.12;26155 B07872.51;26376 B07872.52;27103 B07872.13;27230 B07872.96;30655 B07872.39;30707 B07872.40;31181 B07872.15;31243 B07872.16;32367 B07872.59;32415 B07872.60;32897 B07872.25;32955 B07872.26;33581 B07872.45;33659 B07872.46;34101 B07872.27;34192 B07872.28;33581 B07872.55;33659 B07872.56;34101 B07872.29;34192 B07872.30;34419 B07872.47;34457 B07872.48;34518 B07872.31;34590 B07872.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9932893) 67108864, degreeTerms% "06793 1;06794 -1;25080 -1;25264 -1;25444 -1;25522 -1;28699 -2;28831 -2;29403 -2;29559 -2;31537 -1;31589 -1;31925 -1;31987 -1;32367 -1;32415 -1;32897 -1;32955 -1;33581 -2;33659 -2;34101 -2;34192 -2;34419 -1;34457 -1;34518 -1;34590 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06794 B07872.0;25080 B07872.61;25264 B07872.62;25444 B07872.17;25522 B07872.18;28699 B07872.41;28831 B07872.42;29403 B07872.19;29559 B07872.20;28699 B07872.53;28831 B07872.54;29403 B07872.21;29559 B07872.22;31537 B07872.43;31589 B07872.44;31925 B07872.23;31987 B07872.24;32367 B07872.59;32415 B07872.60;32897 B07872.25;32955 B07872.26;33581 B07872.45;33659 B07872.46;34101 B07872.27;34192 B07872.28;33581 B07872.55;33659 B07872.56;34101 B07872.29;34192 B07872.30;34419 B07872.47;34457 B07872.48;34518 B07872.31;34590 B07872.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows07872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2890351) 67108864, degreeTerms% "03253 1;03256 -1;06804 -1;08131 -1;10683 -2;11593 -2;14017 -1;14387 -1;12984 -1;14530 -1;14810 -2;15231 -2;15448 -1;15691 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03256 B07872.63;06804 B07872.64;08131 B07872.65;10683 B07872.66;11593 B07872.67;10683 B07872.68;11593 B07872.69;14017 B07872.70;14387 B07872.71;12984 B07872.72;14530 B07872.73;14810 B07872.74;15231 B07872.75;14810 B07872.76;15231 B07872.77;15448 B07872.78;15691 B07872.79"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (139987) 33554432, degreeTerms% "03253 1;03260 -1;06739 -1;08131 -1;10555 -2;11593 -2;13956 -1;14387 -1;12871 -1;14530 -1;14756 -2;15231 -2;15441 -1;15691 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03260 B07872.63;06739 B07872.0;08131 B07872.65;10555 B07872.80;11593 B07872.67;10555 B07872.81;11593 B07872.69;13956 B07872.82;14387 B07872.71;12871 B07872.83;14530 B07872.73;14756 B07872.84;15231 B07872.75;14756 B07872.85;15231 B07872.77;15441 B07872.98;15691 B07872.79"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-607283) 67108864, degreeTerms% "03253 1;03255 -1;08415 -1;10683 -1;10555 -1;11593 -1;10991 -1;14017 -1;13956 -1;14387 -1;11097 -1;14810 -1;14756 -1;15231 -1;11783 -1;15448 -1;15441 -1;15691 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03255 B07872.87;08415 B07872.88;10555 B07872.80;10683 B07872.66;11593 B07872.67;10991 B07872.89;13956 B07872.82;14017 B07872.70;14387 B07872.71;11097 B07872.90;14756 B07872.84;14810 B07872.74;15231 B07872.75;11783 B07872.91;15441 B07872.98;15448 B07872.78;15691 B07872.79"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-607283) 67108864, degreeTerms% "03253 1;03255 -1;08415 -1;10683 -1;10555 -1;11593 -1;10991 -1;14017 -1;13956 -1;14387 -1;11097 -1;14810 -1;14756 -1;15231 -1;11783 -1;15448 -1;15441 -1;15691 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-688441) 33554432, degreeTerms% "03253 1;03254 -1;09107 -1;12984 -1;12871 -1;14530 -1;11097 -2;14810 -2;14756 -2;15231 -2;11783 -1;15448 -1;15441 -1;15691 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03254 B07872.63;09107 B07872.92;12871 B07872.83;12984 B07872.72;14530 B07872.73;11097 B07872.90;14756 B07872.84;14810 B07872.74;15231 B07872.75;11097 B07872.93;14756 B07872.85;14810 B07872.76;15231 B07872.77;11783 B07872.91;15441 B07872.98;15448 B07872.78;15691 B07872.79"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (10999) 67108864, degreeTerms% "06799 1;06804 -1;16639 -1;17416 -1;18784 -2;19841 -2;23112 -1;23445 -1;22388 -1;24428 -1;26373 -2;27233 -2;30708 -1;31244 -1;25266 -1;25524 -1;28834 -2;29562 -2;31590 -1;31988 -1;32416 -1;32956 -1;33660 -2;34193 -2;34458 -1;34591 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06804 B07872.0;16639 B07872.94;17416 B07872.2;18784 B07872.34;19841 B07872.4;18784 B07872.50;19841 B07872.6;23112 B07872.36;23445 B07872.8;22388 B07872.58;24428 B07872.95;26373 B07872.38;27233 B07872.12;26373 B07872.52;27233 B07872.96;30708 B07872.40;31244 B07872.16;25266 B07872.62;25524 B07872.18;28834 B07872.42;29562 B07872.20;28834 B07872.54;29562 B07872.22;31590 B07872.44;31988 B07872.24;32416 B07872.60;32956 B07872.26;33660 B07872.46;34193 B07872.28;33660 B07872.56;34193 B07872.30;34458 B07872.48;34591 B07872.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-428967) 33554432, degreeTerms% "06799 1;06803 -1;17249 -1;17416 -1;19655 -2;19841 -2;23364 -1;23445 -1;24352 -1;24428 -1;27106 -2;27233 -2;31183 -1;31244 -1;25447 -1;25524 -1;29406 -2;29562 -2;31927 -1;31988 -1;32898 -1;32956 -1;34102 -2;34193 -2;34519 -1;34591 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06803 B07872.0;17249 B07872.1;17416 B07872.2;19655 B07872.3;19841 B07872.4;19655 B07872.5;19841 B07872.6;23364 B07872.7;23445 B07872.8;24352 B07872.9;24428 B07872.95;27106 B07872.11;27233 B07872.12;27106 B07872.13;27233 B07872.96;31183 B07872.15;31244 B07872.16;25447 B07872.17;25524 B07872.18;29406 B07872.19;29562 B07872.20;29406 B07872.21;29562 B07872.22;31927 B07872.23;31988 B07872.24;32898 B07872.25;32956 B07872.26;34102 B07872.27;34193 B07872.28;34102 B07872.29;34193 B07872.30;34519 B07872.31;34591 B07872.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-126345) 16777216, degreeTerms% "06799 1;06802 -1;18505 -1;18784 -1;19655 -1;19841 -1;22837 -1;23112 -1;23364 -1;23445 -1;26152 -1;26373 -1;27106 -1;27233 -1;30657 -1;30708 -1;31183 -1;31244 -1;28702 -1;28834 -1;29406 -1;29562 -1;31539 -1;31590 -1;31927 -1;31988 -1;33582 -1;33660 -1;34102 -1;34193 -1;34420 -1;34458 -1;34519 -1;34591 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06802 B07872.97;18505 B07872.33;18784 B07872.34;19655 B07872.3;19841 B07872.4;22837 B07872.35;23112 B07872.36;23364 B07872.7;23445 B07872.8;26152 B07872.37;26373 B07872.38;27106 B07872.11;27233 B07872.12;30657 B07872.39;30708 B07872.40;31183 B07872.15;31244 B07872.16;28702 B07872.41;28834 B07872.42;29406 B07872.19;29562 B07872.20;31539 B07872.43;31590 B07872.44;31927 B07872.23;31988 B07872.24;33582 B07872.45;33660 B07872.46;34102 B07872.27;34193 B07872.28;34420 B07872.47;34458 B07872.48;34519 B07872.31;34591 B07872.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-126345) 16777216, degreeTerms% "06799 1;06802 -1;18505 -1;18784 -1;19655 -1;19841 -1;22837 -1;23112 -1;23364 -1;23445 -1;26152 -1;26373 -1;27106 -1;27233 -1;30657 -1;30708 -1;31183 -1;31244 -1;28702 -1;28834 -1;29406 -1;29562 -1;31539 -1;31590 -1;31927 -1;31988 -1;33582 -1;33660 -1;34102 -1;34193 -1;34420 -1;34458 -1;34519 -1;34591 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-40291) 2097152, degreeTerms% "06799 1;06801 -1;21950 -1;22388 -1;24352 -1;24428 -1;26152 -2;26373 -2;27106 -2;27233 -2;30657 -1;30708 -1;31183 -1;31244 -1;32368 -1;32416 -1;32898 -1;32956 -1;33582 -2;33660 -2;34102 -2;34193 -2;34420 -1;34458 -1;34519 -1;34591 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06801 B07872.0;21950 B07872.57;22388 B07872.58;24352 B07872.9;24428 B07872.95;26152 B07872.37;26373 B07872.38;27106 B07872.11;27233 B07872.12;26152 B07872.51;26373 B07872.52;27106 B07872.13;27233 B07872.96;30657 B07872.39;30708 B07872.40;31183 B07872.15;31244 B07872.16;32368 B07872.59;32416 B07872.60;32898 B07872.25;32956 B07872.26;33582 B07872.45;33660 B07872.46;34102 B07872.27;34193 B07872.28;33582 B07872.55;33660 B07872.56;34102 B07872.29;34193 B07872.30;34420 B07872.47;34458 B07872.48;34519 B07872.31;34591 B07872.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2201345) 67108864, degreeTerms% "06799 1;06800 -1;25082 -1;25266 -1;25447 -1;25524 -1;28702 -2;28834 -2;29406 -2;29562 -2;31539 -1;31590 -1;31927 -1;31988 -1;32368 -1;32416 -1;32898 -1;32956 -1;33582 -2;33660 -2;34102 -2;34193 -2;34420 -1;34458 -1;34519 -1;34591 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06800 B07872.0;25082 B07872.61;25266 B07872.62;25447 B07872.17;25524 B07872.18;28702 B07872.41;28834 B07872.42;29406 B07872.19;29562 B07872.20;28702 B07872.53;28834 B07872.54;29406 B07872.21;29562 B07872.22;31539 B07872.43;31590 B07872.44;31927 B07872.23;31988 B07872.24;32368 B07872.59;32416 B07872.60;32898 B07872.25;32956 B07872.26;33582 B07872.45;33660 B07872.46;34102 B07872.27;34193 B07872.28;33582 B07872.55;33660 B07872.56;34102 B07872.29;34193 B07872.30;34420 B07872.47;34458 B07872.48;34519 B07872.31;34591 B07872.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-795119) 67108864, degreeTerms% "03269 1;03272 -1;06810 -1;08136 -1;10662 -2;11600 -2;14030 -1;14393 -1;13029 -1;14535 -1;14785 -2;15255 -2;15424 -1;15697 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03272 B07872.63;06810 B07872.64;08136 B07872.65;10662 B07872.66;11600 B07872.67;10662 B07872.68;11600 B07872.69;14030 B07872.70;14393 B07872.71;13029 B07872.72;14535 B07872.99;14785 B07872.74;15255 B07872.75;14785 B07872.76;15255 B07872.77;15424 B07872.78;15697 B07872.79"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-237759) 8388608, degreeTerms% "03269 1;03273 -1;06809 -1;08136 -1;10660 -2;11600 -2;14029 -1;14393 -1;13027 -1;14535 -1;14783 -2;15255 -2;15423 -1;15697 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03273 B07872.63;06809 B07872.0;08136 B07872.65;10660 B07872.80;11600 B07872.67;10660 B07872.81;11600 B07872.69;14029 B07872.82;14393 B07872.71;13027 B07872.83;14535 B07872.99;14783 B07872.100;15255 B07872.75;14783 B07872.101;15255 B07872.77;15423 B07872.98;15697 B07872.79"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-508421) 67108864, degreeTerms% "03269 1;03271 -1;08396 -1;10662 -1;10660 -1;11600 -1;10973 -1;14030 -1;14029 -1;14393 -1;11078 -1;14785 -1;14783 -1;15255 -1;11773 -1;15424 -1;15423 -1;15697 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03271 B07872.87;08396 B07872.88;10660 B07872.80;10662 B07872.66;11600 B07872.67;10973 B07872.89;14029 B07872.82;14030 B07872.70;14393 B07872.71;11078 B07872.90;14783 B07872.100;14785 B07872.74;15255 B07872.75;11773 B07872.91;15423 B07872.98;15424 B07872.78;15697 B07872.79"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-508421) 67108864, degreeTerms% "03269 1;03271 -1;08396 -1;10662 -1;10660 -1;11600 -1;10973 -1;14030 -1;14029 -1;14393 -1;11078 -1;14785 -1;14783 -1;15255 -1;11773 -1;15424 -1;15423 -1;15697 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-779959) 67108864, degreeTerms% "03269 1;03270 -1;09144 -1;13029 -1;13027 -1;14535 -1;11078 -2;14785 -2;14783 -2;15255 -2;11773 -1;15424 -1;15423 -1;15697 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03270 B07872.63;09144 B07872.92;13027 B07872.83;13029 B07872.72;14535 B07872.99;11078 B07872.90;14783 B07872.100;14785 B07872.74;15255 B07872.75;11078 B07872.93;14783 B07872.101;14785 B07872.76;15255 B07872.77;11773 B07872.91;15423 B07872.98;15424 B07872.78;15697 B07872.79"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-146003) 67108864, degreeTerms% "06805 1;06810 -1;16640 -1;17417 -1;18781 -2;19842 -2;23114 -1;23446 -1;22395 -1;24429 -1;26372 -2;27237 -2;30709 -1;31245 -1;25269 -1;25527 -1;28840 -2;29568 -2;31591 -1;31989 -1;32417 -1;32957 -1;33661 -2;34194 -2;34459 -1;34592 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06810 B07872.0;16640 B07872.94;17417 B07872.2;18781 B07872.34;19842 B07872.4;18781 B07872.50;19842 B07872.6;23114 B07872.36;23446 B07872.8;22395 B07872.58;24429 B07872.10;26372 B07872.38;27237 B07872.12;26372 B07872.52;27237 B07872.96;30709 B07872.40;31245 B07872.16;25269 B07872.62;25527 B07872.18;28840 B07872.42;29568 B07872.20;28840 B07872.54;29568 B07872.22;31591 B07872.44;31989 B07872.24;32417 B07872.60;32957 B07872.26;33661 B07872.46;34194 B07872.28;33661 B07872.56;34194 B07872.30;34459 B07872.48;34592 B07872.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1136559) 67108864, degreeTerms% "06805 1;06809 -1;17253 -1;17417 -1;19657 -2;19842 -2;23366 -1;23446 -1;24363 -1;24429 -1;27115 -2;27237 -2;31184 -1;31245 -1;25450 -1;25527 -1;29412 -2;29568 -2;31928 -1;31989 -1;32899 -1;32957 -1;34103 -2;34194 -2;34520 -1;34592 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06809 B07872.0;17253 B07872.102;17417 B07872.2;19657 B07872.3;19842 B07872.4;19657 B07872.5;19842 B07872.6;23366 B07872.7;23446 B07872.8;24363 B07872.9;24429 B07872.10;27115 B07872.11;27237 B07872.12;27115 B07872.13;27237 B07872.96;31184 B07872.15;31245 B07872.16;25450 B07872.103;25527 B07872.18;29412 B07872.19;29568 B07872.20;29412 B07872.21;29568 B07872.22;31928 B07872.23;31989 B07872.24;32899 B07872.25;32957 B07872.26;34103 B07872.27;34194 B07872.28;34103 B07872.29;34194 B07872.30;34520 B07872.31;34592 B07872.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (15739) 4194304, degreeTerms% "06805 1;06808 -1;18502 -1;18781 -1;19657 -1;19842 -1;22839 -1;23114 -1;23366 -1;23446 -1;26151 -1;26372 -1;27115 -1;27237 -1;30658 -1;30709 -1;31184 -1;31245 -1;28708 -1;28840 -1;29412 -1;29568 -1;31540 -1;31591 -1;31928 -1;31989 -1;33583 -1;33661 -1;34103 -1;34194 -1;34421 -1;34459 -1;34520 -1;34592 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06808 B07872.97;18502 B07872.33;18781 B07872.34;19657 B07872.3;19842 B07872.4;22839 B07872.35;23114 B07872.36;23366 B07872.7;23446 B07872.8;26151 B07872.37;26372 B07872.38;27115 B07872.11;27237 B07872.12;30658 B07872.39;30709 B07872.40;31184 B07872.15;31245 B07872.16;28708 B07872.41;28840 B07872.42;29412 B07872.19;29568 B07872.20;31540 B07872.43;31591 B07872.44;31928 B07872.23;31989 B07872.24;33583 B07872.45;33661 B07872.46;34103 B07872.27;34194 B07872.28;34421 B07872.47;34459 B07872.48;34520 B07872.31;34592 B07872.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (15739) 4194304, degreeTerms% "06805 1;06808 -1;18502 -1;18781 -1;19657 -1;19842 -1;22839 -1;23114 -1;23366 -1;23446 -1;26151 -1;26372 -1;27115 -1;27237 -1;30658 -1;30709 -1;31184 -1;31245 -1;28708 -1;28840 -1;29412 -1;29568 -1;31540 -1;31591 -1;31928 -1;31989 -1;33583 -1;33661 -1;34103 -1;34194 -1;34421 -1;34459 -1;34520 -1;34592 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-49305) 4194304, degreeTerms% "06805 1;06807 -1;21957 -1;22395 -1;24363 -1;24429 -1;26151 -2;26372 -2;27115 -2;27237 -2;30658 -1;30709 -1;31184 -1;31245 -1;32369 -1;32417 -1;32899 -1;32957 -1;33583 -2;33661 -2;34103 -2;34194 -2;34421 -1;34459 -1;34520 -1;34592 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06807 B07872.0;21957 B07872.57;22395 B07872.58;24363 B07872.9;24429 B07872.10;26151 B07872.37;26372 B07872.38;27115 B07872.11;27237 B07872.12;26151 B07872.51;26372 B07872.52;27115 B07872.13;27237 B07872.96;30658 B07872.39;30709 B07872.40;31184 B07872.15;31245 B07872.16;32369 B07872.59;32417 B07872.60;32899 B07872.25;32957 B07872.26;33583 B07872.45;33661 B07872.46;34103 B07872.27;34194 B07872.28;33583 B07872.55;33661 B07872.56;34103 B07872.29;34194 B07872.30;34421 B07872.47;34459 B07872.48;34520 B07872.31;34592 B07872.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (423965) 33554432, degreeTerms% "06805 1;06806 -1;25085 -1;25269 -1;25450 -1;25527 -1;28708 -2;28840 -2;29412 -2;29568 -2;31540 -1;31591 -1;31928 -1;31989 -1;32369 -1;32417 -1;32899 -1;32957 -1;33583 -2;33661 -2;34103 -2;34194 -2;34421 -1;34459 -1;34520 -1;34592 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06806 B07872.0;25085 B07872.61;25269 B07872.62;25450 B07872.103;25527 B07872.18;28708 B07872.41;28840 B07872.42;29412 B07872.19;29568 B07872.20;28708 B07872.53;28840 B07872.54;29412 B07872.21;29568 B07872.22;31540 B07872.43;31591 B07872.44;31928 B07872.23;31989 B07872.24;32369 B07872.59;32417 B07872.60;32899 B07872.25;32957 B07872.26;33583 B07872.45;33661 B07872.46;34103 B07872.27;34194 B07872.28;33583 B07872.55;33661 B07872.56;34103 B07872.29;34194 B07872.30;34421 B07872.47;34459 B07872.48;34520 B07872.31;34592 B07872.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-506299) 67108864, degreeTerms% "03281 1;03284 -1;06816 -1;08140 -1;10732 -2;11610 -2;14056 -1;14402 -1;13194 -1;14541 -1;14886 -2;15263 -2;15514 -1;15703 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03284 B07872.104;06816 B07872.105;08140 B07872.106;10732 B07872.107;11610 B07872.108;10732 B07872.109;11610 B07872.110;14056 B07872.111;14402 B07872.112;13194 B07872.113;14541 B07872.114;14886 B07872.115;15263 B07872.116;14886 B07872.117;15263 B07872.118;15514 B07872.119;15703 B07872.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-153119) 16777216, degreeTerms% "03281 1;03285 -1;06815 -1;08140 -1;10731 -2;11610 -2;14055 -1;14402 -1;13192 -1;14541 -1;14885 -2;15263 -2;15513 -1;15703 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03285 B07872.104;06815 B07872.121;08140 B07872.106;10731 B07872.122;11610 B07872.108;10731 B07872.123;11610 B07872.110;14055 B07872.124;14402 B07872.112;13192 B07872.125;14541 B07872.114;14885 B07872.126;15263 B07872.116;14885 B07872.127;15263 B07872.118;15513 B07872.128;15703 B07872.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-590311) 67108864, degreeTerms% "03281 1;03283 -1;09032 -1;10732 -1;10731 -1;11610 -1;13393 -1;14056 -1;14055 -1;14402 -1;14028 -1;14886 -1;14885 -1;15263 -1;15426 -1;15514 -1;15513 -1;15703 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03283 B07872.129;09032 B07872.130;10731 B07872.122;10732 B07872.107;11610 B07872.108;13393 B07872.131;14055 B07872.124;14056 B07872.111;14402 B07872.112;14028 B07872.132;14885 B07872.126;14886 B07872.115;15263 B07872.116;15426 B07872.133;15513 B07872.128;15514 B07872.119;15703 B07872.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-590311) 67108864, degreeTerms% "03281 1;03283 -1;09032 -1;10732 -1;10731 -1;11610 -1;13393 -1;14056 -1;14055 -1;14402 -1;14028 -1;14886 -1;14885 -1;15263 -1;15426 -1;15514 -1;15513 -1;15703 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-703141) 67108864, degreeTerms% "03281 1;03282 -1;12087 -1;13194 -1;13192 -1;14541 -1;14028 -2;14886 -2;14885 -2;15263 -2;15426 -1;15514 -1;15513 -1;15703 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03282 B07872.104;12087 B07872.134;13192 B07872.125;13194 B07872.113;14541 B07872.114;14028 B07872.132;14885 B07872.126;14886 B07872.115;15263 B07872.116;14028 B07872.135;14885 B07872.127;14886 B07872.117;15263 B07872.118;15426 B07872.133;15513 B07872.128;15514 B07872.119;15703 B07872.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-35161) 2097152, degreeTerms% "06811 1;06816 -1;16641 -1;17418 -1;18791 -2;19844 -2;23118 -1;23448 -1;22444 -1;24431 -1;26382 -2;27239 -2;30710 -1;31246 -1;25270 -1;25528 -1;28841 -2;29569 -2;31592 -1;31990 -1;32476 -1;33027 -1;33753 -2;34300 -2;34532 -1;34643 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06816 B07872.121;16641 B07872.136;17418 B07872.137;18791 B07872.138;19844 B07872.139;18791 B07872.140;19844 B07872.141;23118 B07872.142;23448 B07872.143;22444 B07872.144;24431 B07872.145;26382 B07872.146;27239 B07872.147;26382 B07872.148;27239 B07872.149;30710 B07872.150;31246 B07872.151;25270 B07872.152;25528 B07872.153;28841 B07872.154;29569 B07872.155;28841 B07872.156;29569 B07872.157;31592 B07872.158;31990 B07872.159;32476 B07872.160;33027 B07872.161;33753 B07872.162;34300 B07872.163;33753 B07872.164;34300 B07872.165;34532 B07872.166;34643 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-272527) 16777216, degreeTerms% "06811 1;06815 -1;17254 -1;17418 -1;19660 -2;19844 -2;23370 -1;23448 -1;24364 -1;24431 -1;27118 -2;27239 -2;31185 -1;31246 -1;25451 -1;25528 -1;29413 -2;29569 -2;31929 -1;31990 -1;32958 -1;33027 -1;34195 -2;34300 -2;34593 -1;34643 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06815 B07872.121;17254 B07872.168;17418 B07872.137;19660 B07872.169;19844 B07872.139;19660 B07872.170;19844 B07872.141;23370 B07872.171;23448 B07872.143;24364 B07872.172;24431 B07872.145;27118 B07872.173;27239 B07872.147;27118 B07872.174;27239 B07872.149;31185 B07872.175;31246 B07872.151;25451 B07872.176;25528 B07872.153;29413 B07872.177;29569 B07872.155;29413 B07872.178;29569 B07872.157;31929 B07872.179;31990 B07872.159;32958 B07872.180;33027 B07872.161;34195 B07872.181;34300 B07872.163;34195 B07872.182;34300 B07872.165;34593 B07872.183;34643 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-133613) 8388608, degreeTerms% "06811 1;06814 -1;18567 -1;18791 -1;19660 -1;19844 -1;22843 -1;23118 -1;23370 -1;23448 -1;26227 -1;26382 -1;27118 -1;27239 -1;30659 -1;30710 -1;31185 -1;31246 -1;28709 -1;28841 -1;29413 -1;29569 -1;31541 -1;31592 -1;31929 -1;31990 -1;33662 -1;33753 -1;34195 -1;34300 -1;34460 -1;34532 -1;34593 -1;34643 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06814 B07872.184;18567 B07872.185;18791 B07872.138;19660 B07872.169;19844 B07872.139;22843 B07872.186;23118 B07872.142;23370 B07872.171;23448 B07872.143;26227 B07872.187;26382 B07872.146;27118 B07872.173;27239 B07872.147;30659 B07872.188;30710 B07872.150;31185 B07872.175;31246 B07872.151;28709 B07872.189;28841 B07872.154;29413 B07872.177;29569 B07872.155;31541 B07872.190;31592 B07872.158;31929 B07872.179;31990 B07872.159;33662 B07872.191;33753 B07872.162;34195 B07872.181;34300 B07872.163;34460 B07872.192;34532 B07872.166;34593 B07872.183;34643 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-133613) 8388608, degreeTerms% "06811 1;06814 -1;18567 -1;18791 -1;19660 -1;19844 -1;22843 -1;23118 -1;23370 -1;23448 -1;26227 -1;26382 -1;27118 -1;27239 -1;30659 -1;30710 -1;31185 -1;31246 -1;28709 -1;28841 -1;29413 -1;29569 -1;31541 -1;31592 -1;31929 -1;31990 -1;33662 -1;33753 -1;34195 -1;34300 -1;34460 -1;34532 -1;34593 -1;34643 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-427227) 33554432, degreeTerms% "06811 1;06813 -1;21997 -1;22444 -1;24364 -1;24431 -1;26227 -2;26382 -2;27118 -2;27239 -2;30659 -1;30710 -1;31185 -1;31246 -1;32418 -1;32476 -1;32958 -1;33027 -1;33662 -2;33753 -2;34195 -2;34300 -2;34460 -1;34532 -1;34593 -1;34643 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06813 B07872.121;21997 B07872.193;22444 B07872.144;24364 B07872.172;24431 B07872.145;26227 B07872.187;26382 B07872.146;27118 B07872.173;27239 B07872.147;26227 B07872.194;26382 B07872.148;27118 B07872.174;27239 B07872.149;30659 B07872.188;30710 B07872.150;31185 B07872.175;31246 B07872.151;32418 B07872.195;32476 B07872.160;32958 B07872.180;33027 B07872.161;33662 B07872.191;33753 B07872.162;34195 B07872.181;34300 B07872.163;33662 B07872.196;33753 B07872.164;34195 B07872.182;34300 B07872.165;34460 B07872.192;34532 B07872.166;34593 B07872.183;34643 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1464573) 67108864, degreeTerms% "06811 1;06812 -1;25086 -1;25270 -1;25451 -1;25528 -1;28709 -2;28841 -2;29413 -2;29569 -2;31541 -1;31592 -1;31929 -1;31990 -1;32418 -1;32476 -1;32958 -1;33027 -1;33662 -2;33753 -2;34195 -2;34300 -2;34460 -1;34532 -1;34593 -1;34643 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06812 B07872.121;25086 B07872.197;25270 B07872.152;25451 B07872.176;25528 B07872.153;28709 B07872.189;28841 B07872.154;29413 B07872.177;29569 B07872.155;28709 B07872.198;28841 B07872.156;29413 B07872.178;29569 B07872.157;31541 B07872.190;31592 B07872.158;31929 B07872.179;31990 B07872.159;32418 B07872.195;32476 B07872.160;32958 B07872.180;33027 B07872.161;33662 B07872.191;33753 B07872.162;34195 B07872.181;34300 B07872.163;33662 B07872.196;33753 B07872.164;34195 B07872.182;34300 B07872.165;34460 B07872.192;34532 B07872.166;34593 B07872.183;34643 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1784405) 67108864, degreeTerms% "03301 1;03306 -1;06823 -1;08146 -1;10737 -1;11616 -1;10744 -1;11623 -1;14063 -1;14408 -1;13201 -1;14547 -1;14891 -1;15270 -1;14912 -1;15277 -1;15526 -1;15715 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03306 B07872.104;06823 B07872.121;08146 B07872.106;10737 B07872.122;11616 B07872.108;10744 B07872.123;11623 B07872.110;14063 B07872.124;14408 B07872.112;13201 B07872.125;14547 B07872.199;14891 B07872.126;15270 B07872.116;14912 B07872.127;15277 B07872.200;15526 B07872.128;15715 B07872.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-299975) 67108864, degreeTerms% "03301 1;03305 -1;06841 -1;08146 -1;10764 -1;11616 -1;10771 -1;11623 -1;14081 -1;14408 -1;13224 -1;14547 -1;14918 -1;15270 -1;14932 -1;15277 -1;15538 -1;15715 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03305 B07872.104;06841 B07872.105;08146 B07872.106;10764 B07872.107;11616 B07872.108;10771 B07872.109;11623 B07872.110;14081 B07872.111;14408 B07872.112;13224 B07872.113;14547 B07872.199;14918 B07872.115;15270 B07872.116;14932 B07872.117;15277 B07872.200;15538 B07872.119;15715 B07872.120"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-873861) 67108864, degreeTerms% "03301 1;03304 -1;08940 -1;10737 -1;10764 -1;11616 -1;13400 -1;14063 -1;14081 -1;14408 -1;13878 -1;14891 -1;14918 -1;15270 -1;15433 -1;15526 -1;15538 -1;15715 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03304 B07872.104;08940 B07872.130;10737 B07872.122;10764 B07872.107;11616 B07872.108;13400 B07872.131;14063 B07872.124;14081 B07872.111;14408 B07872.112;13878 B07872.132;14891 B07872.126;14918 B07872.115;15270 B07872.116;15433 B07872.133;15526 B07872.128;15538 B07872.119;15715 B07872.120"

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-368963) 67108864, degreeTerms% "03301 1;03303 -1;09039 -1;10744 -1;10771 -1;11623 -1;13400 -1;14063 -1;14081 -1;14408 -1;14035 -1;14912 -1;14932 -1;15277 -1;15433 -1;15526 -1;15538 -1;15715 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03303 B07872.104;09039 B07872.201;10744 B07872.123;10771 B07872.109;11623 B07872.110;13400 B07872.131;14063 B07872.124;14081 B07872.111;14408 B07872.112;14035 B07872.135;14912 B07872.127;14932 B07872.117;15277 B07872.200;15433 B07872.133;15526 B07872.128;15538 B07872.119;15715 B07872.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-288491) 67108864, degreeTerms% "03301 1;03302 -1;12094 -1;13201 -1;13224 -1;14547 -1;13878 -1;14891 -1;14918 -1;15270 -1;14035 -1;14912 -1;14932 -1;15277 -1;15433 -1;15526 -1;15538 -1;15715 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03302 B07872.104;12094 B07872.134;13201 B07872.125;13224 B07872.113;14547 B07872.199;13878 B07872.132;14891 B07872.126;14918 B07872.115;15270 B07872.116;14035 B07872.135;14912 B07872.127;14932 B07872.117;15277 B07872.200;15433 B07872.133;15526 B07872.128;15538 B07872.119;15715 B07872.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (100851) 67108864, degreeTerms% "06817 1;06823 -1;16642 -1;17419 -1;18792 -1;19845 -1;18793 -1;19846 -1;23119 -1;23449 -1;22445 -1;24432 -1;26383 -1;27240 -1;26386 -1;27241 -1;30712 -1;31248 -1;25272 -1;25530 -1;28843 -1;29571 -1;28844 -1;29572 -1;31594 -1;31992 -1;32477 -1;33028 -1;33754 -1;34301 -1;33755 -1;34302 -1;34533 -1;34644 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06823 B07872.121;16642 B07872.136;17419 B07872.137;18792 B07872.138;19845 B07872.139;18793 B07872.140;19846 B07872.141;23119 B07872.142;23449 B07872.143;22445 B07872.144;24432 B07872.202;26383 B07872.146;27240 B07872.147;26386 B07872.148;27241 B07872.203;30712 B07872.150;31248 B07872.151;25272 B07872.152;25530 B07872.153;28843 B07872.154;29571 B07872.155;28844 B07872.156;29572 B07872.157;31594 B07872.158;31992 B07872.159;32477 B07872.160;33028 B07872.161;33754 B07872.162;34301 B07872.163;33755 B07872.164;34302 B07872.165;34533 B07872.166;34644 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-669489) 67108864, degreeTerms% "06817 1;06822 -1;17255 -1;17419 -1;19661 -1;19845 -1;19662 -1;19846 -1;23371 -1;23449 -1;24366 -1;24432 -1;27119 -1;27240 -1;27121 -1;27241 -1;31186 -1;31248 -1;25452 -1;25530 -1;29414 -1;29571 -1;29415 -1;29572 -1;31930 -1;31992 -1;32959 -1;33028 -1;34196 -1;34301 -1;34197 -1;34302 -1;34594 -1;34644 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06822 B07872.121;17255 B07872.168;17419 B07872.137;19661 B07872.169;19845 B07872.139;19662 B07872.170;19846 B07872.141;23371 B07872.171;23449 B07872.143;24366 B07872.172;24432 B07872.202;27119 B07872.173;27240 B07872.147;27121 B07872.174;27241 B07872.203;31186 B07872.175;31248 B07872.151;25452 B07872.176;25530 B07872.153;29414 B07872.177;29571 B07872.155;29415 B07872.178;29572 B07872.157;31930 B07872.179;31992 B07872.159;32959 B07872.180;33028 B07872.161;34196 B07872.181;34301 B07872.163;34197 B07872.182;34302 B07872.165;34594 B07872.183;34644 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-717009) 33554432, degreeTerms% "06817 1;06821 -1;18558 -1;18792 -1;19661 -1;19845 -1;22844 -1;23119 -1;23371 -1;23449 -1;26217 -1;26383 -1;27119 -1;27240 -1;30660 -1;30712 -1;31186 -1;31248 -1;28710 -1;28843 -1;29414 -1;29571 -1;31542 -1;31594 -1;31930 -1;31992 -1;33663 -1;33754 -1;34196 -1;34301 -1;34461 -1;34533 -1;34594 -1;34644 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06821 B07872.121;18558 B07872.185;18792 B07872.138;19661 B07872.169;19845 B07872.139;22844 B07872.186;23119 B07872.142;23371 B07872.171;23449 B07872.143;26217 B07872.187;26383 B07872.146;27119 B07872.173;27240 B07872.147;30660 B07872.188;30712 B07872.150;31186 B07872.175;31248 B07872.151;28710 B07872.189;28843 B07872.154;29414 B07872.177;29571 B07872.155;31542 B07872.190;31594 B07872.158;31930 B07872.179;31992 B07872.159;33663 B07872.191;33754 B07872.162;34196 B07872.181;34301 B07872.163;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (440043) 67108864, degreeTerms% "06817 1;06820 -1;18568 -1;18793 -1;19662 -1;19846 -1;22844 -1;23119 -1;23371 -1;23449 -1;26229 -1;26386 -1;27121 -1;27241 -1;30660 -1;30712 -1;31186 -1;31248 -1;28711 -1;28844 -1;29415 -1;29572 -1;31542 -1;31594 -1;31930 -1;31992 -1;33664 -1;33755 -1;34197 -1;34302 -1;34461 -1;34533 -1;34594 -1;34644 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06820 B07872.121;18568 B07872.204;18793 B07872.140;19662 B07872.170;19846 B07872.141;22844 B07872.186;23119 B07872.142;23371 B07872.171;23449 B07872.143;26229 B07872.194;26386 B07872.148;27121 B07872.174;27241 B07872.203;30660 B07872.188;30712 B07872.150;31186 B07872.175;31248 B07872.151;28711 B07872.198;28844 B07872.156;29415 B07872.178;29572 B07872.157;31542 B07872.190;31594 B07872.158;31930 B07872.179;31992 B07872.159;33664 B07872.196;33755 B07872.164;34197 B07872.182;34302 B07872.165;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-126801) 16777216, degreeTerms% "06817 1;06819 -1;21998 -1;22445 -1;24366 -1;24432 -1;26217 -1;26383 -1;27119 -1;27240 -1;26229 -1;26386 -1;27121 -1;27241 -1;30660 -1;30712 -1;31186 -1;31248 -1;32419 -1;32477 -1;32959 -1;33028 -1;33663 -1;33754 -1;34196 -1;34301 -1;33664 -1;33755 -1;34197 -1;34302 -1;34461 -1;34533 -1;34594 -1;34644 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06819 B07872.121;21998 B07872.193;22445 B07872.144;24366 B07872.172;24432 B07872.202;26217 B07872.187;26383 B07872.146;27119 B07872.173;27240 B07872.147;26229 B07872.194;26386 B07872.148;27121 B07872.174;27241 B07872.203;30660 B07872.188;30712 B07872.150;31186 B07872.175;31248 B07872.151;32419 B07872.195;32477 B07872.160;32959 B07872.180;33028 B07872.161;33663 B07872.191;33754 B07872.162;34196 B07872.181;34301 B07872.163;33664 B07872.196;33755 B07872.164;34197 B07872.182;34302 B07872.165;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1081683) 67108864, degreeTerms% "06817 1;06818 -1;25088 -1;25272 -1;25452 -1;25530 -1;28710 -1;28843 -1;29414 -1;29571 -1;28711 -1;28844 -1;29415 -1;29572 -1;31542 -1;31594 -1;31930 -1;31992 -1;32419 -1;32477 -1;32959 -1;33028 -1;33663 -1;33754 -1;34196 -1;34301 -1;33664 -1;33755 -1;34197 -1;34302 -1;34461 -1;34533 -1;34594 -1;34644 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06818 B07872.121;25088 B07872.197;25272 B07872.152;25452 B07872.176;25530 B07872.153;28710 B07872.189;28843 B07872.154;29414 B07872.177;29571 B07872.155;28711 B07872.198;28844 B07872.156;29415 B07872.178;29572 B07872.157;31542 B07872.190;31594 B07872.158;31930 B07872.179;31992 B07872.159;32419 B07872.195;32477 B07872.160;32959 B07872.180;33028 B07872.161;33663 B07872.191;33754 B07872.162;34196 B07872.181;34301 B07872.163;33664 B07872.196;33755 B07872.164;34197 B07872.182;34302 B07872.165;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-432777) 33554432, degreeTerms% "03318 1;03322 -1;06829 -1;08152 -1;10758 -2;11629 -2;14075 -1;14413 -1;13150 -1;14547 -1;14905 -2;15277 -2;15532 -1;15721 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03322 B07872.104;06829 B07872.121;08152 B07872.106;10758 B07872.122;11629 B07872.108;10758 B07872.123;11629 B07872.110;14075 B07872.124;14413 B07872.112;13150 B07872.125;14547 B07872.114;14905 B07872.126;15277 B07872.116;14905 B07872.127;15277 B07872.118;15532 B07872.128;15721 B07872.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-189653) 67108864, degreeTerms% "03318 1;03321 -1;06847 -1;08152 -1;10778 -2;11629 -2;14087 -1;14413 -1;13211 -1;14547 -1;14925 -2;15277 -2;15544 -1;15721 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03321 B07872.104;06847 B07872.105;08152 B07872.106;10778 B07872.107;11629 B07872.108;10778 B07872.109;11629 B07872.110;14087 B07872.111;14413 B07872.112;13211 B07872.113;14547 B07872.114;14925 B07872.115;15277 B07872.116;14925 B07872.117;15277 B07872.118;15544 B07872.119;15721 B07872.120"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-28819) 4194304, degreeTerms% "03318 1;03320 -1;09046 -1;10758 -1;10778 -1;11629 -1;13406 -1;14075 -1;14087 -1;14413 -1;13989 -1;14905 -1;14925 -1;15277 -1;15439 -1;15532 -1;15544 -1;15721 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03320 B07872.129;09046 B07872.130;10758 B07872.122;10778 B07872.107;11629 B07872.108;13406 B07872.131;14075 B07872.124;14087 B07872.111;14413 B07872.112;13989 B07872.132;14905 B07872.126;14925 B07872.115;15277 B07872.116;15439 B07872.133;15532 B07872.128;15544 B07872.119;15721 B07872.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-28819) 4194304, degreeTerms% "03318 1;03320 -1;09046 -1;10758 -1;10778 -1;11629 -1;13406 -1;14075 -1;14087 -1;14413 -1;13989 -1;14905 -1;14925 -1;15277 -1;15439 -1;15532 -1;15544 -1;15721 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07920
end
