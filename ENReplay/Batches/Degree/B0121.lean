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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07680
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-178409) 16777216, degreeTerms% "06696 1;06700 -1;18475 -1;18745 -1;19612 -1;19808 -1;22815 -1;23083 -1;23335 -1;23427 -1;26113 -1;26324 -1;27058 -1;27203 -1;30637 -1;30677 -1;31157 -1;31205 -1;28660 -1;28792 -1;29354 -1;29510 -1;31521 -1;31559 -1;31904 -1;31949 -1;33527 -1;33605 -1;34036 -1;34127 -1;34401 -1;34439 -1;34503 -1;34575 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06700 B07680.17;18475 B07680.66;18745 B07680.20;19612 B07680.51;19808 B07680.21;22815 B07680.67;23083 B07680.24;23335 B07680.53;23427 B07680.25;26113 B07680.68;26324 B07680.28;27058 B07680.55;27203 B07680.29;30637 B07680.69;30677 B07680.32;31157 B07680.57;31205 B07680.33;28660 B07680.70;28792 B07680.36;29354 B07680.59;29510 B07680.37;31521 B07680.71;31559 B07680.40;31904 B07680.61;31949 B07680.41;33527 B07680.72;33605 B07680.44;34036 B07680.63;34127 B07680.45;34401 B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-789031) 67108864, degreeTerms% "06696 1;06699 -1;18483 -1;18754 -1;19621 -1;19817 -1;22815 -1;23083 -1;23335 -1;23427 -1;26130 -1;26351 -1;27077 -1;27214 -1;30637 -1;30677 -1;31157 -1;31205 -1;28669 -1;28801 -1;29364 -1;29520 -1;31521 -1;31559 -1;31904 -1;31949 -1;33537 -1;33615 -1;34047 -1;34138 -1;34401 -1;34439 -1;34503 -1;34575 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06699 B07680.17;18483 B07680.74;18754 B07680.22;19621 B07680.52;19817 B07680.23;22815 B07680.67;23083 B07680.24;23335 B07680.53;23427 B07680.25;26130 B07680.75;26351 B07680.30;27077 B07680.56;27214 B07680.31;30637 B07680.69;30677 B07680.32;31157 B07680.57;31205 B07680.33;28669 B07680.76;28801 B07680.38;29364 B07680.60;29520 B07680.39;31521 B07680.71;31559 B07680.40;31904 B07680.61;31949 B07680.41;33537 B07680.77;33615 B07680.46;34047 B07680.64;34138 B07680.47;34401 B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1906287) 67108864, degreeTerms% "06696 1;06698 -1;21937 -1;22369 -1;24336 -1;24417 -1;26113 -1;26324 -1;27058 -1;27203 -1;26130 -1;26351 -1;27077 -1;27214 -1;30637 -1;30677 -1;31157 -1;31205 -1;32339 -1;32387 -1;32861 -1;32919 -1;33527 -1;33605 -1;34036 -1;34127 -1;33537 -1;33615 -1;34047 -1;34138 -1;34401 -1;34439 -1;34503 -1;34575 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06698 B07680.17;21937 B07680.78;22369 B07680.26;24336 B07680.54;24417 B07680.27;26113 B07680.68;26324 B07680.28;27058 B07680.55;27203 B07680.29;26130 B07680.75;26351 B07680.30;27077 B07680.56;27214 B07680.31;30637 B07680.69;30677 B07680.32;31157 B07680.57;31205 B07680.33;32339 B07680.79;32387 B07680.42;32861 B07680.62;32919 B07680.43;33527 B07680.72;33605 B07680.44;34036 B07680.63;34127 B07680.45;33537 B07680.77;33615 B07680.46;34047 B07680.64;34138 B07680.47;34401 B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2173259) 67108864, degreeTerms% "06696 1;06697 -1;25067 -1;25251 -1;25435 -1;25496 -1;28660 -1;28792 -1;29354 -1;29510 -1;28669 -1;28801 -1;29364 -1;29520 -1;31521 -1;31559 -1;31904 -1;31949 -1;32339 -1;32387 -1;32861 -1;32919 -1;33527 -1;33605 -1;34036 -1;34127 -1;33537 -1;33615 -1;34047 -1;34138 -1;34401 -1;34439 -1;34503 -1;34575 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06697 B07680.17;25067 B07680.80;25251 B07680.34;25435 B07680.58;25496 B07680.35;28660 B07680.70;28792 B07680.36;29354 B07680.59;29510 B07680.37;28669 B07680.76;28801 B07680.38;29364 B07680.60;29520 B07680.39;31521 B07680.71;31559 B07680.40;31904 B07680.61;31949 B07680.41;32339 B07680.79;32387 B07680.42;32861 B07680.62;32919 B07680.43;33527 B07680.72;33605 B07680.44;34036 B07680.63;34127 B07680.45;33537 B07680.77;33615 B07680.46;34047 B07680.64;34138 B07680.47;34401 B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-89141) 33554432, degreeTerms% "03212 1;03217 -1;06709 -1;08106 -1;10452 -1;11524 -1;10508 -1;11569 -1;13880 -1;14367 -1;12928 -1;14525 -1;14700 -1;15189 -1;14799 -1;15239 -1;15430 -1;15675 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03217 B07680.0;06709 B07680.17;08106 B07680.81;10452 B07680.82;11524 B07680.83;10508 B07680.84;11569 B07680.85;13880 B07680.86;14367 B07680.87;12928 B07680.2;14525 B07680.4;14700 B07680.6;15189 B07680.8;14799 B07680.112;15239 B07680.12;15430 B07680.14;15675 B07680.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-27981) 33554432, degreeTerms% "03212 1;03216 -1;06791 -1;08106 -1;10632 -1;11524 -1;10674 -1;11569 -1;13990 -1;14367 -1;13021 -1;14525 -1;14730 -1;15189 -1;14822 -1;15239 -1;15435 -1;15675 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03216 B07680.0;06791 B07680.91;08106 B07680.81;10632 B07680.92;11524 B07680.83;10674 B07680.93;11569 B07680.85;13990 B07680.94;14367 B07680.87;13021 B07680.3;14525 B07680.4;14730 B07680.7;15189 B07680.8;14822 B07680.95;15239 B07680.12;15435 B07680.15;15675 B07680.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (44779) 33554432, degreeTerms% "03212 1;03215 -1;08355 -1;10452 -1;10632 -1;11524 -1;10979 -1;13880 -1;13990 -1;14367 -1;11085 -1;14700 -1;14730 -1;15189 -1;11778 -1;15430 -1;15435 -1;15675 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03215 B07680.0;08355 B07680.97;10452 B07680.82;10632 B07680.92;11524 B07680.83;10979 B07680.98;13880 B07680.86;13990 B07680.94;14367 B07680.87;11085 B07680.5;14700 B07680.6;14730 B07680.7;15189 B07680.8;11778 B07680.13;15430 B07680.14;15435 B07680.15;15675 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (10707) 16777216, degreeTerms% "03212 1;03214 -1;08409 -1;10508 -1;10674 -1;11569 -1;10979 -1;13880 -1;13990 -1;14367 -1;11111 -1;14799 -1;14822 -1;15239 -1;11778 -1;15430 -1;15435 -1;15675 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03214 B07680.0;08409 B07680.102;10508 B07680.84;10674 B07680.93;11569 B07680.85;10979 B07680.98;13880 B07680.86;13990 B07680.94;14367 B07680.87;11111 B07680.9;14799 B07680.112;14822 B07680.95;15239 B07680.12;11778 B07680.13;15430 B07680.14;15435 B07680.15;15675 B07680.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-705867) 33554432, degreeTerms% "03212 1;03213 -1;09150 -1;12928 -1;13021 -1;14525 -1;11085 -1;14700 -1;14730 -1;15189 -1;11111 -1;14799 -1;14822 -1;15239 -1;11778 -1;15430 -1;15435 -1;15675 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03213 B07680.0;09150 B07680.1;12928 B07680.2;13021 B07680.3;14525 B07680.4;11085 B07680.5;14700 B07680.6;14730 B07680.7;15189 B07680.8;11111 B07680.9;14799 B07680.112;14822 B07680.95;15239 B07680.12;11778 B07680.13;15430 B07680.14;15435 B07680.15;15675 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1345817) 67108864, degreeTerms% "06703 1;06709 -1;16623 -1;17398 -1;18742 -1;19809 -1;18751 -1;19818 -1;23084 -1;23428 -1;22373 -1;24419 -1;26323 -1;27206 -1;26350 -1;27217 -1;30678 -1;31206 -1;25253 -1;25498 -1;28795 -1;29513 -1;28804 -1;29523 -1;31560 -1;31950 -1;32388 -1;32920 -1;33606 -1;34128 -1;33616 -1;34139 -1;34440 -1;34576 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06709 B07680.17;16623 B07680.18;17398 B07680.19;18742 B07680.20;19809 B07680.21;18751 B07680.22;19818 B07680.23;23084 B07680.24;23428 B07680.25;22373 B07680.26;24419 B07680.27;26323 B07680.28;27206 B07680.29;26350 B07680.30;27217 B07680.31;30678 B07680.32;31206 B07680.33;25253 B07680.34;25498 B07680.35;28795 B07680.36;29513 B07680.37;28804 B07680.38;29523 B07680.39;31560 B07680.40;31950 B07680.41;32388 B07680.42;32920 B07680.43;33606 B07680.44;34128 B07680.45;33616 B07680.46;34139 B07680.47;34440 B07680.48;34576 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-263457) 67108864, degreeTerms% "06703 1;06708 -1;17244 -1;17398 -1;19613 -1;19809 -1;19622 -1;19818 -1;23336 -1;23428 -1;24341 -1;24419 -1;27061 -1;27206 -1;27080 -1;27217 -1;31158 -1;31206 -1;25437 -1;25498 -1;29357 -1;29513 -1;29367 -1;29523 -1;31905 -1;31950 -1;32862 -1;32920 -1;34037 -1;34128 -1;34048 -1;34139 -1;34504 -1;34576 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06708 B07680.17;17244 B07680.50;17398 B07680.19;19613 B07680.51;19809 B07680.21;19622 B07680.52;19818 B07680.23;23336 B07680.53;23428 B07680.25;24341 B07680.54;24419 B07680.27;27061 B07680.55;27206 B07680.29;27080 B07680.56;27217 B07680.31;31158 B07680.57;31206 B07680.33;25437 B07680.58;25498 B07680.35;29357 B07680.59;29513 B07680.37;29367 B07680.60;29523 B07680.39;31905 B07680.61;31950 B07680.41;32862 B07680.62;32920 B07680.43;34037 B07680.63;34128 B07680.45;34048 B07680.64;34139 B07680.47;34504 B07680.65;34576 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-11487) 33554432, degreeTerms% "06703 1;06707 -1;18472 -1;18742 -1;19613 -1;19809 -1;22816 -1;23084 -1;23336 -1;23428 -1;26112 -1;26323 -1;27061 -1;27206 -1;30638 -1;30678 -1;31158 -1;31206 -1;28663 -1;28795 -1;29357 -1;29513 -1;31522 -1;31560 -1;31905 -1;31950 -1;33528 -1;33606 -1;34037 -1;34128 -1;34402 -1;34440 -1;34504 -1;34576 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06707 B07680.17;18472 B07680.66;18742 B07680.20;19613 B07680.51;19809 B07680.21;22816 B07680.67;23084 B07680.24;23336 B07680.53;23428 B07680.25;26112 B07680.68;26323 B07680.28;27061 B07680.55;27206 B07680.29;30638 B07680.69;30678 B07680.32;31158 B07680.57;31206 B07680.33;28663 B07680.70;28795 B07680.36;29357 B07680.59;29513 B07680.37;31522 B07680.71;31560 B07680.40;31905 B07680.61;31950 B07680.41;33528 B07680.72;33606 B07680.44;34037 B07680.63;34128 B07680.45;34402 B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1083677) 67108864, degreeTerms% "06703 1;06706 -1;18480 -1;18751 -1;19622 -1;19818 -1;22816 -1;23084 -1;23336 -1;23428 -1;26129 -1;26350 -1;27080 -1;27217 -1;30638 -1;30678 -1;31158 -1;31206 -1;28672 -1;28804 -1;29367 -1;29523 -1;31522 -1;31560 -1;31905 -1;31950 -1;33538 -1;33616 -1;34048 -1;34139 -1;34402 -1;34440 -1;34504 -1;34576 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06706 B07680.17;18480 B07680.74;18751 B07680.22;19622 B07680.52;19818 B07680.23;22816 B07680.67;23084 B07680.24;23336 B07680.53;23428 B07680.25;26129 B07680.75;26350 B07680.30;27080 B07680.56;27217 B07680.31;30638 B07680.69;30678 B07680.32;31158 B07680.57;31206 B07680.33;28672 B07680.76;28804 B07680.38;29367 B07680.60;29523 B07680.39;31522 B07680.71;31560 B07680.40;31905 B07680.61;31950 B07680.41;33538 B07680.77;33616 B07680.46;34048 B07680.64;34139 B07680.47;34402 B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-232583) 33554432, degreeTerms% "06703 1;06705 -1;21941 -1;22373 -1;24341 -1;24419 -1;26112 -1;26323 -1;27061 -1;27206 -1;26129 -1;26350 -1;27080 -1;27217 -1;30638 -1;30678 -1;31158 -1;31206 -1;32340 -1;32388 -1;32862 -1;32920 -1;33528 -1;33606 -1;34037 -1;34128 -1;33538 -1;33616 -1;34048 -1;34139 -1;34402 -1;34440 -1;34504 -1;34576 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06705 B07680.17;21941 B07680.78;22373 B07680.26;24341 B07680.54;24419 B07680.27;26112 B07680.68;26323 B07680.28;27061 B07680.55;27206 B07680.29;26129 B07680.75;26350 B07680.30;27080 B07680.56;27217 B07680.31;30638 B07680.69;30678 B07680.32;31158 B07680.57;31206 B07680.33;32340 B07680.79;32388 B07680.42;32862 B07680.62;32920 B07680.43;33528 B07680.72;33606 B07680.44;34037 B07680.63;34128 B07680.45;33538 B07680.77;33616 B07680.46;34048 B07680.64;34139 B07680.47;34402 B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1150529) 67108864, degreeTerms% "06703 1;06704 -1;25069 -1;25253 -1;25437 -1;25498 -1;28663 -1;28795 -1;29357 -1;29513 -1;28672 -1;28804 -1;29367 -1;29523 -1;31522 -1;31560 -1;31905 -1;31950 -1;32340 -1;32388 -1;32862 -1;32920 -1;33528 -1;33606 -1;34037 -1;34128 -1;33538 -1;33616 -1;34048 -1;34139 -1;34402 -1;34440 -1;34504 -1;34576 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06704 B07680.17;25069 B07680.80;25253 B07680.34;25437 B07680.58;25498 B07680.35;28663 B07680.70;28795 B07680.36;29357 B07680.59;29513 B07680.37;28672 B07680.76;28804 B07680.38;29367 B07680.60;29523 B07680.39;31522 B07680.71;31560 B07680.40;31905 B07680.61;31950 B07680.41;32340 B07680.79;32388 B07680.42;32862 B07680.62;32920 B07680.43;33528 B07680.72;33606 B07680.44;34037 B07680.63;34128 B07680.45;33538 B07680.77;33616 B07680.46;34048 B07680.64;34139 B07680.47;34402 B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-139797) 16777216, degreeTerms% "03229 1;03233 -1;06715 -1;08112 -1;10536 -2;11582 -2;13938 -1;14378 -1;12835 -1;14496 -1;14726 -2;15203 -2;15490 -1;15681 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03233 B07680.0;06715 B07680.17;08112 B07680.81;10536 B07680.82;11582 B07680.83;10536 B07680.84;11582 B07680.85;13938 B07680.86;14378 B07680.87;12835 B07680.2;14496 B07680.101;14726 B07680.88;15203 B07680.8;14726 B07680.10;15203 B07680.89;15490 B07680.90;15681 B07680.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-326325) 8388608, degreeTerms% "03229 1;03232 -1;06797 -1;08112 -1;10723 -2;11582 -2;14010 -1;14378 -1;12963 -1;14496 -1;14860 -2;15203 -2;15507 -1;15681 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03232 B07680.0;06797 B07680.91;08112 B07680.81;10723 B07680.92;11582 B07680.83;10723 B07680.93;11582 B07680.85;14010 B07680.94;14378 B07680.87;12963 B07680.3;14496 B07680.101;14860 B07680.7;15203 B07680.8;14860 B07680.95;15203 B07680.89;15507 B07680.15;15681 B07680.16"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-955575) 67108864, degreeTerms% "03229 1;03231 -1;08470 -1;10536 -1;10723 -1;11582 -1;11068 -1;13938 -1;14010 -1;14378 -1;11199 -1;14726 -1;14860 -1;15203 -1;11824 -1;15490 -1;15507 -1;15681 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03231 B07680.96;08470 B07680.97;10536 B07680.82;10723 B07680.92;11582 B07680.83;11068 B07680.98;13938 B07680.86;14010 B07680.94;14378 B07680.87;11199 B07680.5;14726 B07680.88;14860 B07680.7;15203 B07680.8;11824 B07680.13;15490 B07680.90;15507 B07680.15;15681 B07680.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-955575) 67108864, degreeTerms% "03229 1;03231 -1;08470 -1;10536 -1;10723 -1;11582 -1;11068 -1;13938 -1;14010 -1;14378 -1;11199 -1;14726 -1;14860 -1;15203 -1;11824 -1;15490 -1;15507 -1;15681 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4066955) 67108864, degreeTerms% "03229 1;03230 -1;09091 -1;12835 -1;12963 -1;14496 -1;11199 -2;14726 -2;14860 -2;15203 -2;11824 -1;15490 -1;15507 -1;15681 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03230 B07680.0;09091 B07680.1;12835 B07680.2;12963 B07680.3;14496 B07680.101;11199 B07680.5;14726 B07680.88;14860 B07680.7;15203 B07680.8;11199 B07680.9;14726 B07680.10;14860 B07680.95;15203 B07680.89;11824 B07680.13;15490 B07680.90;15507 B07680.15;15681 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-635651) 33554432, degreeTerms% "06710 1;06715 -1;16624 -1;17399 -1;18755 -2;19820 -2;23094 -1;23430 -1;22357 -1;24412 -1;26327 -2;27208 -2;30679 -1;31207 -1;25254 -1;25506 -1;28813 -2;29533 -2;31561 -1;31951 -1;32389 -1;32921 -1;33617 -2;34140 -2;34441 -1;34577 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06715 B07680.17;16624 B07680.18;17399 B07680.19;18755 B07680.20;19820 B07680.21;18755 B07680.22;19820 B07680.23;23094 B07680.24;23430 B07680.25;22357 B07680.26;24412 B07680.103;26327 B07680.28;27208 B07680.29;26327 B07680.30;27208 B07680.99;30679 B07680.32;31207 B07680.33;25254 B07680.34;25506 B07680.35;28813 B07680.36;29533 B07680.37;28813 B07680.38;29533 B07680.39;31561 B07680.40;31951 B07680.41;32389 B07680.42;32921 B07680.43;33617 B07680.44;34140 B07680.45;33617 B07680.46;34140 B07680.47;34441 B07680.48;34577 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4390051) 67108864, degreeTerms% "06710 1;06714 -1;17245 -1;17399 -1;19624 -2;19820 -2;23339 -1;23430 -1;24325 -1;24412 -1;27063 -2;27208 -2;31159 -1;31207 -1;25444 -1;25506 -1;29377 -2;29533 -2;31906 -1;31951 -1;32863 -1;32921 -1;34049 -2;34140 -2;34505 -1;34577 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06714 B07680.17;17245 B07680.50;17399 B07680.19;19624 B07680.51;19820 B07680.21;19624 B07680.52;19820 B07680.23;23339 B07680.53;23430 B07680.25;24325 B07680.54;24412 B07680.103;27063 B07680.55;27208 B07680.29;27063 B07680.56;27208 B07680.99;31159 B07680.57;31207 B07680.33;25444 B07680.58;25506 B07680.35;29377 B07680.59;29533 B07680.37;29377 B07680.60;29533 B07680.39;31906 B07680.104;31951 B07680.41;32863 B07680.62;32921 B07680.43;34049 B07680.63;34140 B07680.45;34049 B07680.64;34140 B07680.47;34505 B07680.65;34577 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-312657) 8388608, degreeTerms% "06710 1;06713 -1;18484 -1;18755 -1;19624 -1;19820 -1;22819 -1;23094 -1;23339 -1;23430 -1;26116 -1;26327 -1;27063 -1;27208 -1;30639 -1;30679 -1;31159 -1;31207 -1;28681 -1;28813 -1;29377 -1;29533 -1;31523 -1;31561 -1;31906 -1;31951 -1;33539 -1;33617 -1;34049 -1;34140 -1;34403 -1;34441 -1;34505 -1;34577 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06713 B07680.100;18484 B07680.66;18755 B07680.20;19624 B07680.51;19820 B07680.21;22819 B07680.67;23094 B07680.24;23339 B07680.53;23430 B07680.25;26116 B07680.68;26327 B07680.28;27063 B07680.55;27208 B07680.29;30639 B07680.69;30679 B07680.32;31159 B07680.57;31207 B07680.33;28681 B07680.70;28813 B07680.36;29377 B07680.59;29533 B07680.37;31523 B07680.105;31561 B07680.40;31906 B07680.104;31951 B07680.41;33539 B07680.72;33617 B07680.44;34049 B07680.63;34140 B07680.45;34403 B07680.73;34441 B07680.48;34505 B07680.65;34577 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-312657) 8388608, degreeTerms% "06710 1;06713 -1;18484 -1;18755 -1;19624 -1;19820 -1;22819 -1;23094 -1;23339 -1;23430 -1;26116 -1;26327 -1;27063 -1;27208 -1;30639 -1;30679 -1;31159 -1;31207 -1;28681 -1;28813 -1;29377 -1;29533 -1;31523 -1;31561 -1;31906 -1;31951 -1;33539 -1;33617 -1;34049 -1;34140 -1;34403 -1;34441 -1;34505 -1;34577 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3205309) 67108864, degreeTerms% "06710 1;06712 -1;21927 -1;22357 -1;24325 -1;24412 -1;26116 -2;26327 -2;27063 -2;27208 -2;30639 -1;30679 -1;31159 -1;31207 -1;32341 -1;32389 -1;32863 -1;32921 -1;33539 -2;33617 -2;34049 -2;34140 -2;34403 -1;34441 -1;34505 -1;34577 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06712 B07680.17;21927 B07680.78;22357 B07680.26;24325 B07680.54;24412 B07680.103;26116 B07680.68;26327 B07680.28;27063 B07680.55;27208 B07680.29;26116 B07680.75;26327 B07680.30;27063 B07680.56;27208 B07680.99;30639 B07680.69;30679 B07680.32;31159 B07680.57;31207 B07680.33;32341 B07680.79;32389 B07680.42;32863 B07680.62;32921 B07680.43;33539 B07680.72;33617 B07680.44;34049 B07680.63;34140 B07680.45;33539 B07680.77;33617 B07680.46;34049 B07680.64;34140 B07680.47;34403 B07680.73;34441 B07680.48;34505 B07680.65;34577 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2833413) 67108864, degreeTerms% "06710 1;06711 -1;25070 -1;25254 -1;25444 -1;25506 -1;28681 -2;28813 -2;29377 -2;29533 -2;31523 -1;31561 -1;31906 -1;31951 -1;32341 -1;32389 -1;32863 -1;32921 -1;33539 -2;33617 -2;34049 -2;34140 -2;34403 -1;34441 -1;34505 -1;34577 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06711 B07680.17;25070 B07680.80;25254 B07680.34;25444 B07680.58;25506 B07680.35;28681 B07680.70;28813 B07680.36;29377 B07680.59;29533 B07680.37;28681 B07680.76;28813 B07680.38;29377 B07680.60;29533 B07680.39;31523 B07680.105;31561 B07680.40;31906 B07680.104;31951 B07680.41;32341 B07680.79;32389 B07680.42;32863 B07680.62;32921 B07680.43;33539 B07680.72;33617 B07680.44;34049 B07680.63;34140 B07680.45;33539 B07680.77;33617 B07680.46;34049 B07680.64;34140 B07680.47;34403 B07680.73;34441 B07680.48;34505 B07680.65;34577 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-516045) 67108864, degreeTerms% "06716 1;06721 -1;16625 -1;17401 -1;18757 -2;19821 -2;23095 -1;23431 -1;22360 -1;24415 -1;26330 -2;27210 -2;30680 -1;31208 -1;25241 -1;25500 -1;28806 -2;29525 -2;31562 -1;31952 -1;32390 -1;32922 -1;33618 -2;34141 -2;34442 -1;34578 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06721 B07680.17;16625 B07680.18;17401 B07680.19;18757 B07680.20;19821 B07680.21;18757 B07680.22;19821 B07680.23;23095 B07680.24;23431 B07680.25;22360 B07680.26;24415 B07680.103;26330 B07680.28;27210 B07680.29;26330 B07680.30;27210 B07680.99;30680 B07680.32;31208 B07680.33;25241 B07680.34;25500 B07680.35;28806 B07680.36;29525 B07680.37;28806 B07680.38;29525 B07680.39;31562 B07680.40;31952 B07680.41;32390 B07680.42;32922 B07680.43;33618 B07680.44;34141 B07680.45;33618 B07680.46;34141 B07680.47;34442 B07680.48;34578 B07680.49"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (164999) 67108864, degreeTerms% "06716 1;06720 -1;17246 -1;17401 -1;19625 -2;19821 -2;23340 -1;23431 -1;24327 -1;24415 -1;27065 -2;27210 -2;31160 -1;31208 -1;25439 -1;25500 -1;29369 -2;29525 -2;31907 -1;31952 -1;32864 -1;32922 -1;34050 -2;34141 -2;34506 -1;34578 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06720 B07680.17;17246 B07680.50;17401 B07680.19;19625 B07680.51;19821 B07680.21;19625 B07680.52;19821 B07680.23;23340 B07680.53;23431 B07680.25;24327 B07680.54;24415 B07680.103;27065 B07680.55;27210 B07680.29;27065 B07680.56;27210 B07680.99;31160 B07680.57;31208 B07680.33;25439 B07680.58;25500 B07680.35;29369 B07680.59;29525 B07680.37;29369 B07680.60;29525 B07680.39;31907 B07680.61;31952 B07680.41;32864 B07680.62;32922 B07680.43;34050 B07680.63;34141 B07680.45;34050 B07680.64;34141 B07680.47;34506 B07680.65;34578 B07680.49"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1131313) 67108864, degreeTerms% "06716 1;06719 -1;18485 -1;18757 -1;19625 -1;19821 -1;22820 -1;23095 -1;23340 -1;23431 -1;26118 -1;26330 -1;27065 -1;27210 -1;30640 -1;30680 -1;31160 -1;31208 -1;28674 -1;28806 -1;29369 -1;29525 -1;31524 -1;31562 -1;31907 -1;31952 -1;33540 -1;33618 -1;34050 -1;34141 -1;34404 -1;34442 -1;34506 -1;34578 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06719 B07680.100;18485 B07680.66;18757 B07680.20;19625 B07680.51;19821 B07680.21;22820 B07680.67;23095 B07680.24;23340 B07680.53;23431 B07680.25;26118 B07680.68;26330 B07680.28;27065 B07680.55;27210 B07680.29;30640 B07680.69;30680 B07680.32;31160 B07680.57;31208 B07680.33;28674 B07680.70;28806 B07680.36;29369 B07680.59;29525 B07680.37;31524 B07680.71;31562 B07680.40;31907 B07680.61;31952 B07680.41;33540 B07680.72;33618 B07680.44;34050 B07680.63;34141 B07680.45;34404 B07680.73;34442 B07680.48;34506 B07680.65;34578 B07680.49"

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

noncomputable def row13 : WeightedRow := ⟨mkRat (1131313) 67108864, degreeTerms% "06716 1;06719 -1;18485 -1;18757 -1;19625 -1;19821 -1;22820 -1;23095 -1;23340 -1;23431 -1;26118 -1;26330 -1;27065 -1;27210 -1;30640 -1;30680 -1;31160 -1;31208 -1;28674 -1;28806 -1;29369 -1;29525 -1;31524 -1;31562 -1;31907 -1;31952 -1;33540 -1;33618 -1;34050 -1;34141 -1;34404 -1;34442 -1;34506 -1;34578 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-27771) 16777216, degreeTerms% "06716 1;06718 -1;21929 -1;22360 -1;24327 -1;24415 -1;26118 -2;26330 -2;27065 -2;27210 -2;30640 -1;30680 -1;31160 -1;31208 -1;32342 -1;32390 -1;32864 -1;32922 -1;33540 -2;33618 -2;34050 -2;34141 -2;34404 -1;34442 -1;34506 -1;34578 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06718 B07680.17;21929 B07680.78;22360 B07680.26;24327 B07680.54;24415 B07680.103;26118 B07680.68;26330 B07680.28;27065 B07680.55;27210 B07680.29;26118 B07680.75;26330 B07680.30;27065 B07680.56;27210 B07680.99;30640 B07680.69;30680 B07680.32;31160 B07680.57;31208 B07680.33;32342 B07680.79;32390 B07680.42;32864 B07680.62;32922 B07680.43;33540 B07680.72;33618 B07680.44;34050 B07680.63;34141 B07680.45;33540 B07680.77;33618 B07680.46;34050 B07680.64;34141 B07680.47;34404 B07680.73;34442 B07680.48;34506 B07680.65;34578 B07680.49"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-588651) 33554432, degreeTerms% "06716 1;06717 -1;25057 -1;25241 -1;25439 -1;25500 -1;28674 -2;28806 -2;29369 -2;29525 -2;31524 -1;31562 -1;31907 -1;31952 -1;32342 -1;32390 -1;32864 -1;32922 -1;33540 -2;33618 -2;34050 -2;34141 -2;34404 -1;34442 -1;34506 -1;34578 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06717 B07680.17;25057 B07680.80;25241 B07680.34;25439 B07680.58;25500 B07680.35;28674 B07680.70;28806 B07680.36;29369 B07680.59;29525 B07680.37;28674 B07680.76;28806 B07680.38;29369 B07680.60;29525 B07680.39;31524 B07680.71;31562 B07680.40;31907 B07680.61;31952 B07680.41;32342 B07680.79;32390 B07680.42;32864 B07680.62;32922 B07680.43;33540 B07680.72;33618 B07680.44;34050 B07680.63;34141 B07680.45;33540 B07680.77;33618 B07680.46;34050 B07680.64;34141 B07680.47;34404 B07680.73;34442 B07680.48;34506 B07680.65;34578 B07680.49"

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

end EN.Certificate.ReplayDegreeRows.Rows07760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2509307) 67108864, degreeTerms% "03186 1;03190 -1;06728 -1;08099 -1;10550 -1;11516 -1;10571 -1;11561 -1;13945 -1;14359 -1;12867 -1;14515 -1;14744 -1;15167 -1;14772 -1;15218 -1;15499 -1;15667 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03190 B07680.0;06728 B07680.91;08099 B07680.81;10550 B07680.92;11516 B07680.83;10571 B07680.93;11561 B07680.85;13945 B07680.94;14359 B07680.87;12867 B07680.3;14515 B07680.4;14744 B07680.7;15167 B07680.8;14772 B07680.11;15218 B07680.12;15499 B07680.15;15667 B07680.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1120341) 67108864, degreeTerms% "03186 1;03195 -1;06701 -1;08099 -1;10471 -1;11516 -1;10527 -1;11561 -1;13872 -1;14359 -1;12898 -1;14515 -1;14711 -1;15167 -1;14841 -1;15218 -1;15482 -1;15667 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03195 B07680.0;06701 B07680.17;08099 B07680.81;10471 B07680.82;11516 B07680.83;10527 B07680.84;11561 B07680.85;13872 B07680.86;14359 B07680.87;12898 B07680.2;14515 B07680.4;14711 B07680.6;15167 B07680.8;14841 B07680.10;15218 B07680.12;15482 B07680.14;15667 B07680.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-942067) 33554432, degreeTerms% "03186 1;03189 -1;08389 -1;10550 -1;10471 -1;11516 -1;11042 -1;13945 -1;13872 -1;14359 -1;11144 -1;14744 -1;14711 -1;15167 -1;11817 -1;15499 -1;15482 -1;15667 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03189 B07680.0;08389 B07680.97;10471 B07680.82;10550 B07680.92;11516 B07680.83;11042 B07680.98;13872 B07680.86;13945 B07680.94;14359 B07680.87;11144 B07680.5;14711 B07680.6;14744 B07680.7;15167 B07680.8;11817 B07680.13;15482 B07680.14;15499 B07680.15;15667 B07680.16"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-378997) 8388608, degreeTerms% "03186 1;03188 -1;08462 -1;10571 -1;10527 -1;11561 -1;11042 -1;13945 -1;13872 -1;14359 -1;11226 -1;14772 -1;14841 -1;15218 -1;11817 -1;15499 -1;15482 -1;15667 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03188 B07680.0;08462 B07680.102;10527 B07680.84;10571 B07680.93;11561 B07680.85;11042 B07680.98;13872 B07680.86;13945 B07680.94;14359 B07680.87;11226 B07680.114;14841 B07680.10;14772 B07680.11;15218 B07680.12;11817 B07680.13;15482 B07680.14;15499 B07680.15;15667 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5312735) 67108864, degreeTerms% "03186 1;03187 -1;09121 -1;12867 -1;12898 -1;14515 -1;11144 -1;14744 -1;14711 -1;15167 -1;11226 -1;14772 -1;14841 -1;15218 -1;11817 -1;15499 -1;15482 -1;15667 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03187 B07680.0;09121 B07680.116;12898 B07680.2;12867 B07680.3;14515 B07680.4;11144 B07680.5;14711 B07680.6;14744 B07680.7;15167 B07680.8;11226 B07680.114;14841 B07680.10;14772 B07680.11;15218 B07680.12;11817 B07680.13;15482 B07680.14;15499 B07680.15;15667 B07680.16"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-45761) 67108864, degreeTerms% "06722 1;06728 -1;16626 -1;17402 -1;18758 -1;19822 -1;18761 -1;19823 -1;23096 -1;23432 -1;22363 -1;24417 -1;26331 -1;27211 -1;26335 -1;27214 -1;30683 -1;31212 -1;25255 -1;25508 -1;28814 -1;29535 -1;28815 -1;29536 -1;31565 -1;31956 -1;32393 -1;32926 -1;33622 -1;34146 -1;33623 -1;34147 -1;34445 -1;34579 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06728 B07680.17;16626 B07680.18;17402 B07680.19;18758 B07680.20;19822 B07680.21;18761 B07680.22;19823 B07680.23;23096 B07680.24;23432 B07680.25;22363 B07680.26;24417 B07680.103;26331 B07680.28;27211 B07680.29;26335 B07680.30;27214 B07680.99;30683 B07680.32;31212 B07680.33;25255 B07680.34;25508 B07680.35;28814 B07680.36;29535 B07680.37;28815 B07680.38;29536 B07680.39;31565 B07680.40;31956 B07680.41;32393 B07680.42;32926 B07680.43;33622 B07680.44;34146 B07680.45;33623 B07680.46;34147 B07680.47;34445 B07680.48;34579 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-608169) 16777216, degreeTerms% "06722 1;06727 -1;17242 -1;17402 -1;19626 -1;19822 -1;19627 -1;19823 -1;23341 -1;23432 -1;24329 -1;24417 -1;27066 -1;27211 -1;27069 -1;27214 -1;31162 -1;31212 -1;25435 -1;25508 -1;29379 -1;29535 -1;29380 -1;29536 -1;31911 -1;31956 -1;32868 -1;32926 -1;34055 -1;34146 -1;34056 -1;34147 -1;34507 -1;34579 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06727 B07680.17;17242 B07680.117;17402 B07680.19;19626 B07680.51;19822 B07680.21;19627 B07680.52;19823 B07680.23;23341 B07680.53;23432 B07680.25;24329 B07680.54;24417 B07680.103;27066 B07680.55;27211 B07680.29;27069 B07680.56;27214 B07680.99;31162 B07680.57;31212 B07680.33;25435 B07680.118;25508 B07680.35;29379 B07680.59;29535 B07680.37;29380 B07680.60;29536 B07680.39;31911 B07680.104;31956 B07680.41;32868 B07680.62;32926 B07680.43;34055 B07680.63;34146 B07680.45;34056 B07680.64;34147 B07680.47;34507 B07680.65;34579 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (137203) 16777216, degreeTerms% "06722 1;06726 -1;18486 -1;18758 -1;19626 -1;19822 -1;22821 -1;23096 -1;23341 -1;23432 -1;26119 -1;26331 -1;27066 -1;27211 -1;30641 -1;30683 -1;31162 -1;31212 -1;28682 -1;28814 -1;29379 -1;29535 -1;31527 -1;31565 -1;31911 -1;31956 -1;33544 -1;33622 -1;34055 -1;34146 -1;34407 -1;34445 -1;34507 -1;34579 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06726 B07680.17;18486 B07680.66;18758 B07680.20;19626 B07680.51;19822 B07680.21;22821 B07680.67;23096 B07680.24;23341 B07680.53;23432 B07680.25;26119 B07680.68;26331 B07680.28;27066 B07680.55;27211 B07680.29;30641 B07680.69;30683 B07680.32;31162 B07680.57;31212 B07680.33;28682 B07680.70;28814 B07680.36;29379 B07680.59;29535 B07680.37;31527 B07680.105;31565 B07680.40;31911 B07680.104;31956 B07680.41;33544 B07680.72;33622 B07680.44;34055 B07680.63;34146 B07680.45;34407 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-138993) 16777216, degreeTerms% "06722 1;06725 -1;18489 -1;18761 -1;19627 -1;19823 -1;22821 -1;23096 -1;23341 -1;23432 -1;26123 -1;26335 -1;27069 -1;27214 -1;30641 -1;30683 -1;31162 -1;31212 -1;28683 -1;28815 -1;29380 -1;29536 -1;31527 -1;31565 -1;31911 -1;31956 -1;33545 -1;33623 -1;34056 -1;34147 -1;34407 -1;34445 -1;34507 -1;34579 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06725 B07680.17;18489 B07680.74;18761 B07680.22;19627 B07680.52;19823 B07680.23;22821 B07680.67;23096 B07680.24;23341 B07680.53;23432 B07680.25;26123 B07680.75;26335 B07680.30;27069 B07680.56;27214 B07680.99;30641 B07680.69;30683 B07680.32;31162 B07680.57;31212 B07680.33;28683 B07680.76;28815 B07680.38;29380 B07680.60;29536 B07680.39;31527 B07680.105;31565 B07680.40;31911 B07680.104;31956 B07680.41;33545 B07680.77;33623 B07680.46;34056 B07680.64;34147 B07680.47;34407 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (35233) 4194304, degreeTerms% "06722 1;06724 -1;21932 -1;22363 -1;24329 -1;24417 -1;26119 -1;26331 -1;27066 -1;27211 -1;26123 -1;26335 -1;27069 -1;27214 -1;30641 -1;30683 -1;31162 -1;31212 -1;32345 -1;32393 -1;32868 -1;32926 -1;33544 -1;33622 -1;34055 -1;34146 -1;33545 -1;33623 -1;34056 -1;34147 -1;34407 -1;34445 -1;34507 -1;34579 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06724 B07680.17;21932 B07680.78;22363 B07680.26;24329 B07680.54;24417 B07680.103;26119 B07680.68;26331 B07680.28;27066 B07680.55;27211 B07680.29;26123 B07680.75;26335 B07680.30;27069 B07680.56;27214 B07680.99;30641 B07680.69;30683 B07680.32;31162 B07680.57;31212 B07680.33;32345 B07680.79;32393 B07680.42;32868 B07680.62;32926 B07680.43;33544 B07680.72;33622 B07680.44;34055 B07680.63;34146 B07680.45;33545 B07680.77;33623 B07680.46;34056 B07680.64;34147 B07680.47;34407 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (12765) 16777216, degreeTerms% "06722 1;06723 -1;25071 -1;25255 -1;25435 -1;25508 -1;28682 -1;28814 -1;29379 -1;29535 -1;28683 -1;28815 -1;29380 -1;29536 -1;31527 -1;31565 -1;31911 -1;31956 -1;32345 -1;32393 -1;32868 -1;32926 -1;33544 -1;33622 -1;34055 -1;34146 -1;33545 -1;33623 -1;34056 -1;34147 -1;34407 -1;34445 -1;34507 -1;34579 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06723 B07680.17;25071 B07680.80;25255 B07680.34;25435 B07680.118;25508 B07680.35;28682 B07680.70;28814 B07680.36;29379 B07680.59;29535 B07680.37;28683 B07680.76;28815 B07680.38;29380 B07680.60;29536 B07680.39;31527 B07680.105;31565 B07680.40;31911 B07680.104;31956 B07680.41;32345 B07680.79;32393 B07680.42;32868 B07680.62;32926 B07680.43;33544 B07680.72;33622 B07680.44;34055 B07680.63;34146 B07680.45;33545 B07680.77;33623 B07680.46;34056 B07680.64;34147 B07680.47;34407 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2736503) 67108864, degreeTerms% "03241 1;03244 -1;06734 -1;08122 -1;10578 -2;11587 -2;13951 -1;14382 -1;12854 -1;14511 -1;14765 -2;15214 -2;15505 -1;15686 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03244 B07680.0;06734 B07680.91;08122 B07680.81;10578 B07680.92;11587 B07680.83;10578 B07680.93;11587 B07680.85;13951 B07680.94;14382 B07680.87;12854 B07680.3;14511 B07680.101;14765 B07680.119;15214 B07680.8;14765 B07680.11;15214 B07680.89;15505 B07680.120;15686 B07680.16"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1527285) 33554432, degreeTerms% "03241 1;03245 -1;06733 -1;08122 -1;10576 -2;11587 -2;13950 -1;14382 -1;12852 -1;14511 -1;14763 -2;15214 -2;15503 -1;15686 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03245 B07680.0;06733 B07680.17;08122 B07680.81;10576 B07680.82;11587 B07680.83;10576 B07680.84;11587 B07680.85;13950 B07680.86;14382 B07680.87;12852 B07680.2;14511 B07680.101;14763 B07680.88;15214 B07680.8;14763 B07680.10;15214 B07680.89;15503 B07680.90;15686 B07680.16"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-900331) 33554432, degreeTerms% "03241 1;03243 -1;08476 -1;10578 -1;10576 -1;11587 -1;11073 -1;13951 -1;13950 -1;14382 -1;11205 -1;14765 -1;14763 -1;15214 -1;11829 -1;15505 -1;15503 -1;15686 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03243 B07680.96;08476 B07680.97;10576 B07680.82;10578 B07680.92;11587 B07680.83;11073 B07680.98;13950 B07680.86;13951 B07680.94;14382 B07680.87;11205 B07680.5;14763 B07680.88;14765 B07680.119;15214 B07680.8;11829 B07680.13;15503 B07680.90;15505 B07680.120;15686 B07680.16"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-900331) 33554432, degreeTerms% "03241 1;03243 -1;08476 -1;10578 -1;10576 -1;11587 -1;11073 -1;13951 -1;13950 -1;14382 -1;11205 -1;14765 -1;14763 -1;15214 -1;11829 -1;15505 -1;15503 -1;15686 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-166011) 67108864, degreeTerms% "03241 1;03242 -1;09096 -1;12854 -1;12852 -1;14511 -1;11205 -2;14765 -2;14763 -2;15214 -2;11829 -1;15505 -1;15503 -1;15686 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03242 B07680.0;09096 B07680.1;12852 B07680.2;12854 B07680.3;14511 B07680.101;11205 B07680.5;14763 B07680.88;14765 B07680.119;15214 B07680.8;11205 B07680.9;14763 B07680.10;14765 B07680.11;15214 B07680.89;11829 B07680.13;15503 B07680.90;15505 B07680.120;15686 B07680.16"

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

end EN.Certificate.ReplayDegreeRows.Rows07776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1991181) 33554432, degreeTerms% "06729 1;06734 -1;16627 -1;17403 -1;18762 -2;19824 -2;23097 -1;23433 -1;22361 -1;24416 -1;26334 -2;27213 -2;30684 -1;31213 -1;25256 -1;25509 -1;28816 -2;29537 -2;31566 -1;31957 -1;32394 -1;32927 -1;33624 -2;34148 -2;34446 -1;34580 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06734 B07680.17;16627 B07680.18;17403 B07680.19;18762 B07680.20;19824 B07680.21;18762 B07680.22;19824 B07680.23;23097 B07680.24;23433 B07680.25;22361 B07680.26;24416 B07680.103;26334 B07680.28;27213 B07680.29;26334 B07680.30;27213 B07680.99;30684 B07680.32;31213 B07680.33;25256 B07680.34;25509 B07680.35;28816 B07680.36;29537 B07680.37;28816 B07680.38;29537 B07680.39;31566 B07680.40;31957 B07680.41;32394 B07680.42;32927 B07680.43;33624 B07680.44;34148 B07680.45;33624 B07680.46;34148 B07680.47;34446 B07680.48;34580 B07680.49"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-814661) 33554432, degreeTerms% "06729 1;06733 -1;17247 -1;17403 -1;19629 -2;19824 -2;23343 -1;23433 -1;24328 -1;24416 -1;27068 -2;27213 -2;31163 -1;31213 -1;25445 -1;25509 -1;29381 -2;29537 -2;31912 -1;31957 -1;32869 -1;32927 -1;34057 -2;34148 -2;34508 -1;34580 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06733 B07680.17;17247 B07680.50;17403 B07680.19;19629 B07680.51;19824 B07680.21;19629 B07680.52;19824 B07680.23;23343 B07680.53;23433 B07680.25;24328 B07680.54;24416 B07680.103;27068 B07680.55;27213 B07680.29;27068 B07680.56;27213 B07680.99;31163 B07680.57;31213 B07680.33;25445 B07680.58;25509 B07680.35;29381 B07680.59;29537 B07680.37;29381 B07680.60;29537 B07680.39;31912 B07680.104;31957 B07680.41;32869 B07680.62;32927 B07680.43;34057 B07680.63;34148 B07680.45;34057 B07680.64;34148 B07680.47;34508 B07680.65;34580 B07680.49"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (262109) 33554432, degreeTerms% "06729 1;06732 -1;18490 -1;18762 -1;19629 -1;19824 -1;22822 -1;23097 -1;23343 -1;23433 -1;26122 -1;26334 -1;27068 -1;27213 -1;30642 -1;30684 -1;31163 -1;31213 -1;28684 -1;28816 -1;29381 -1;29537 -1;31528 -1;31566 -1;31912 -1;31957 -1;33546 -1;33624 -1;34057 -1;34148 -1;34408 -1;34446 -1;34508 -1;34580 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06732 B07680.100;18490 B07680.66;18762 B07680.20;19629 B07680.51;19824 B07680.21;22822 B07680.67;23097 B07680.24;23343 B07680.53;23433 B07680.25;26122 B07680.68;26334 B07680.28;27068 B07680.55;27213 B07680.29;30642 B07680.69;30684 B07680.32;31163 B07680.57;31213 B07680.33;28684 B07680.70;28816 B07680.36;29381 B07680.59;29537 B07680.37;31528 B07680.105;31566 B07680.40;31912 B07680.104;31957 B07680.41;33546 B07680.72;33624 B07680.44;34057 B07680.63;34148 B07680.45;34408 B07680.73;34446 B07680.48;34508 B07680.65;34580 B07680.49"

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

noncomputable def row3 : WeightedRow := ⟨mkRat (262109) 33554432, degreeTerms% "06729 1;06732 -1;18490 -1;18762 -1;19629 -1;19824 -1;22822 -1;23097 -1;23343 -1;23433 -1;26122 -1;26334 -1;27068 -1;27213 -1;30642 -1;30684 -1;31163 -1;31213 -1;28684 -1;28816 -1;29381 -1;29537 -1;31528 -1;31566 -1;31912 -1;31957 -1;33546 -1;33624 -1;34057 -1;34148 -1;34408 -1;34446 -1;34508 -1;34580 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-106957) 16777216, degreeTerms% "06729 1;06731 -1;21930 -1;22361 -1;24328 -1;24416 -1;26122 -2;26334 -2;27068 -2;27213 -2;30642 -1;30684 -1;31163 -1;31213 -1;32346 -1;32394 -1;32869 -1;32927 -1;33546 -2;33624 -2;34057 -2;34148 -2;34408 -1;34446 -1;34508 -1;34580 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06731 B07680.17;21930 B07680.78;22361 B07680.26;24328 B07680.54;24416 B07680.103;26122 B07680.68;26334 B07680.28;27068 B07680.55;27213 B07680.29;26122 B07680.75;26334 B07680.30;27068 B07680.56;27213 B07680.99;30642 B07680.69;30684 B07680.32;31163 B07680.57;31213 B07680.33;32346 B07680.79;32394 B07680.42;32869 B07680.62;32927 B07680.43;33546 B07680.72;33624 B07680.44;34057 B07680.63;34148 B07680.45;33546 B07680.77;33624 B07680.46;34057 B07680.64;34148 B07680.47;34408 B07680.73;34446 B07680.48;34508 B07680.65;34580 B07680.49"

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1421939) 67108864, degreeTerms% "06729 1;06730 -1;25072 -1;25256 -1;25445 -1;25509 -1;28684 -2;28816 -2;29381 -2;29537 -2;31528 -1;31566 -1;31912 -1;31957 -1;32346 -1;32394 -1;32869 -1;32927 -1;33546 -2;33624 -2;34057 -2;34148 -2;34408 -1;34446 -1;34508 -1;34580 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06730 B07680.17;25072 B07680.80;25256 B07680.34;25445 B07680.58;25509 B07680.35;28684 B07680.70;28816 B07680.36;29381 B07680.59;29537 B07680.37;28684 B07680.76;28816 B07680.38;29381 B07680.60;29537 B07680.39;31528 B07680.105;31566 B07680.40;31912 B07680.104;31957 B07680.41;32346 B07680.79;32394 B07680.42;32869 B07680.62;32927 B07680.43;33546 B07680.72;33624 B07680.44;34057 B07680.63;34148 B07680.45;33546 B07680.77;33624 B07680.46;34057 B07680.64;34148 B07680.47;34408 B07680.73;34446 B07680.48;34508 B07680.65;34580 B07680.49"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3452763) 67108864, degreeTerms% "03257 1;03261 -1;06740 -1;08132 -1;10557 -2;11594 -2;13957 -1;14388 -1;12873 -1;14531 -1;14758 -2;15232 -2;15443 -1;15692 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03261 B07680.0;06740 B07680.17;08132 B07680.81;10557 B07680.82;11594 B07680.83;10557 B07680.84;11594 B07680.85;13957 B07680.86;14388 B07680.87;12873 B07680.2;14531 B07680.101;14758 B07680.88;15232 B07680.8;14758 B07680.10;15232 B07680.89;15443 B07680.14;15692 B07680.16"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-436165) 16777216, degreeTerms% "03257 1;03260 -1;06803 -1;08132 -1;10681 -2;11594 -2;14016 -1;14388 -1;12982 -1;14531 -1;14808 -2;15232 -2;15447 -1;15692 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03260 B07680.0;06803 B07680.91;08132 B07680.81;10681 B07680.92;11594 B07680.83;10681 B07680.93;11594 B07680.85;14016 B07680.94;14388 B07680.87;12982 B07680.3;14531 B07680.101;14808 B07680.7;15232 B07680.8;14808 B07680.95;15232 B07680.89;15447 B07680.15;15692 B07680.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-194225) 16777216, degreeTerms% "03257 1;03259 -1;08416 -1;10557 -1;10681 -1;11594 -1;10992 -1;13957 -1;14016 -1;14388 -1;11098 -1;14758 -1;14808 -1;15232 -1;11784 -1;15443 -1;15447 -1;15692 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03259 B07680.96;08416 B07680.97;10557 B07680.82;10681 B07680.92;11594 B07680.83;10992 B07680.98;13957 B07680.86;14016 B07680.94;14388 B07680.87;11098 B07680.5;14758 B07680.88;14808 B07680.7;15232 B07680.8;11784 B07680.13;15443 B07680.14;15447 B07680.15;15692 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-194225) 16777216, degreeTerms% "03257 1;03259 -1;08416 -1;10557 -1;10681 -1;11594 -1;10992 -1;13957 -1;14016 -1;14388 -1;11098 -1;14758 -1;14808 -1;15232 -1;11784 -1;15443 -1;15447 -1;15692 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-819865) 16777216, degreeTerms% "03257 1;03258 -1;09108 -1;12873 -1;12982 -1;14531 -1;11098 -2;14758 -2;14808 -2;15232 -2;11784 -1;15443 -1;15447 -1;15692 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03258 B07680.0;09108 B07680.1;12873 B07680.2;12982 B07680.3;14531 B07680.101;11098 B07680.5;14758 B07680.88;14808 B07680.7;15232 B07680.8;11098 B07680.9;14758 B07680.10;14808 B07680.95;15232 B07680.89;11784 B07680.13;15443 B07680.14;15447 B07680.15;15692 B07680.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-341963) 16777216, degreeTerms% "06735 1;06740 -1;16628 -1;17405 -1;18759 -2;19825 -2;23098 -1;23434 -1;22364 -1;24420 -1;26333 -2;27216 -2;30685 -1;31214 -1;25258 -1;25511 -1;28819 -2;29540 -2;31567 -1;31958 -1;32395 -1;32928 -1;33625 -2;34149 -2;34447 -1;34581 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06740 B07680.17;16628 B07680.18;17405 B07680.19;18759 B07680.20;19825 B07680.21;18759 B07680.22;19825 B07680.23;23098 B07680.24;23434 B07680.25;22364 B07680.26;24420 B07680.103;26333 B07680.28;27216 B07680.29;26333 B07680.30;27216 B07680.99;30685 B07680.32;31214 B07680.33;25258 B07680.34;25511 B07680.35;28819 B07680.36;29540 B07680.37;28819 B07680.38;29540 B07680.39;31567 B07680.40;31958 B07680.41;32395 B07680.42;32928 B07680.43;33625 B07680.44;34149 B07680.45;33625 B07680.46;34149 B07680.47;34447 B07680.48;34581 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (355285) 33554432, degreeTerms% "06735 1;06739 -1;17249 -1;17405 -1;19630 -2;19825 -2;23344 -1;23434 -1;24332 -1;24420 -1;27071 -2;27216 -2;31164 -1;31214 -1;25447 -1;25511 -1;29384 -2;29540 -2;31913 -1;31958 -1;32870 -1;32928 -1;34058 -2;34149 -2;34509 -1;34581 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06739 B07680.17;17249 B07680.50;17405 B07680.19;19630 B07680.51;19825 B07680.21;19630 B07680.52;19825 B07680.23;23344 B07680.53;23434 B07680.25;24332 B07680.54;24420 B07680.103;27071 B07680.55;27216 B07680.29;27071 B07680.56;27216 B07680.99;31164 B07680.57;31214 B07680.33;25447 B07680.58;25511 B07680.35;29384 B07680.59;29540 B07680.37;29384 B07680.60;29540 B07680.39;31913 B07680.104;31958 B07680.41;32870 B07680.62;32928 B07680.43;34058 B07680.63;34149 B07680.45;34058 B07680.64;34149 B07680.47;34509 B07680.65;34581 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-97855) 8388608, degreeTerms% "06735 1;06738 -1;18487 -1;18759 -1;19630 -1;19825 -1;22823 -1;23098 -1;23344 -1;23434 -1;26121 -1;26333 -1;27071 -1;27216 -1;30643 -1;30685 -1;31164 -1;31214 -1;28687 -1;28819 -1;29384 -1;29540 -1;31529 -1;31567 -1;31913 -1;31958 -1;33547 -1;33625 -1;34058 -1;34149 -1;34409 -1;34447 -1;34509 -1;34581 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06738 B07680.100;18487 B07680.66;18759 B07680.20;19630 B07680.51;19825 B07680.21;22823 B07680.67;23098 B07680.24;23344 B07680.53;23434 B07680.25;26121 B07680.68;26333 B07680.28;27071 B07680.55;27216 B07680.29;30643 B07680.69;30685 B07680.32;31164 B07680.57;31214 B07680.33;28687 B07680.70;28819 B07680.36;29384 B07680.59;29540 B07680.37;31529 B07680.105;31567 B07680.40;31913 B07680.104;31958 B07680.41;33547 B07680.72;33625 B07680.44;34058 B07680.63;34149 B07680.45;34409 B07680.73;34447 B07680.48;34509 B07680.65;34581 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-97855) 8388608, degreeTerms% "06735 1;06738 -1;18487 -1;18759 -1;19630 -1;19825 -1;22823 -1;23098 -1;23344 -1;23434 -1;26121 -1;26333 -1;27071 -1;27216 -1;30643 -1;30685 -1;31164 -1;31214 -1;28687 -1;28819 -1;29384 -1;29540 -1;31529 -1;31567 -1;31913 -1;31958 -1;33547 -1;33625 -1;34058 -1;34149 -1;34409 -1;34447 -1;34509 -1;34581 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-23855) 2097152, degreeTerms% "06735 1;06737 -1;21933 -1;22364 -1;24332 -1;24420 -1;26121 -2;26333 -2;27071 -2;27216 -2;30643 -1;30685 -1;31164 -1;31214 -1;32347 -1;32395 -1;32870 -1;32928 -1;33547 -2;33625 -2;34058 -2;34149 -2;34409 -1;34447 -1;34509 -1;34581 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06737 B07680.17;21933 B07680.78;22364 B07680.26;24332 B07680.54;24420 B07680.103;26121 B07680.68;26333 B07680.28;27071 B07680.55;27216 B07680.29;26121 B07680.75;26333 B07680.30;27071 B07680.56;27216 B07680.99;30643 B07680.69;30685 B07680.32;31164 B07680.57;31214 B07680.33;32347 B07680.79;32395 B07680.42;32870 B07680.62;32928 B07680.43;33547 B07680.72;33625 B07680.44;34058 B07680.63;34149 B07680.45;33547 B07680.77;33625 B07680.46;34058 B07680.64;34149 B07680.47;34409 B07680.73;34447 B07680.48;34509 B07680.65;34581 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07792
end
